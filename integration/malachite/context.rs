//! A minimal Malachite `Context` for model checking.
//!
//! Malachite's own test context lives in a crate that pulls in the engine, libp2p and tokio.
//! The driver only needs the trait below, so this file supplies small `Copy` data types and no
//! cryptography. A "signature" is the signer's address. Signature verification happens in
//! `core-consensus`, above the driver, and is outside this experiment.
use malachitebft_core_types::{
    self as mt, Context, LinearTimeouts, NilOrVal, Round, SignedExtension, SigningScheme, VoteType,
    VotingPower,
};
use std::fmt;

/// The single height explored. Malachite's test context also starts at height 1.
pub const HEIGHT: Ht = Ht(1);

#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Addr(pub u8);
impl fmt::Display for Addr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "v{}", self.0)
    }
}
impl mt::Address for Addr {}

#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Ht(pub u64);
impl fmt::Display for Ht {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}
impl mt::Height for Ht {
    const ZERO: Self = Ht(0);
    const INITIAL: Self = Ht(1);
    fn increment_by(&self, n: u64) -> Self {
        Ht(self.0 + n)
    }
    fn decrement_by(&self, n: u64) -> Option<Self> {
        self.0.checked_sub(n).map(Ht)
    }
    fn as_u64(&self) -> u64 {
        self.0
    }
}

/// A value is its own identifier. Zero is never a value; the model reserves it for nil.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Val(pub u8);
impl fmt::Display for Val {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}
impl mt::Value for Val {
    type Id = Val;
    fn id(&self) -> Val {
        *self
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Vote {
    pub typ: VoteType,
    pub height: Ht,
    pub round: Round,
    pub value: NilOrVal<Val>,
    pub addr: Addr,
    pub ext: Option<SignedExtension<Mc>>,
}
impl mt::Vote<Mc> for Vote {
    fn height(&self) -> Ht {
        self.height
    }
    fn round(&self) -> Round {
        self.round
    }
    fn value(&self) -> &NilOrVal<Val> {
        &self.value
    }
    fn take_value(self) -> NilOrVal<Val> {
        self.value
    }
    fn vote_type(&self) -> VoteType {
        self.typ
    }
    fn validator_address(&self) -> &Addr {
        &self.addr
    }
    fn extension(&self) -> Option<&SignedExtension<Mc>> {
        self.ext.as_ref()
    }
    fn take_extension(&mut self) -> Option<SignedExtension<Mc>> {
        self.ext.take()
    }
    fn extend(self, ext: SignedExtension<Mc>) -> Self {
        Self {
            ext: Some(ext),
            ..self
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proposal {
    pub height: Ht,
    pub round: Round,
    pub value: Val,
    pub pol_round: Round,
    pub addr: Addr,
}
impl mt::Proposal<Mc> for Proposal {
    fn height(&self) -> Ht {
        self.height
    }
    fn round(&self) -> Round {
        self.round
    }
    fn value(&self) -> &Val {
        &self.value
    }
    fn take_value(self) -> Val {
        self.value
    }
    fn pol_round(&self) -> Round {
        self.pol_round
    }
    fn validator_address(&self) -> &Addr {
        &self.addr
    }
}

/// Proposal parts are never streamed in this model.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Part;
impl mt::ProposalPart<Mc> for Part {
    fn is_first(&self) -> bool {
        true
    }
    fn is_last(&self) -> bool {
        true
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Validator {
    pub addr: Addr,
    pub key: u8,
    pub power: VotingPower,
}
impl mt::Validator<Mc> for Validator {
    fn address(&self) -> &Addr {
        &self.addr
    }
    fn public_key(&self) -> &u8 {
        &self.key
    }
    fn voting_power(&self) -> VotingPower {
        self.power
    }
}

/// Equal voting power, ordered by address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Validators(pub Vec<Validator>);
impl Validators {
    pub fn equal(n: u8) -> Self {
        Self(
            (0..n)
                .map(|i| Validator {
                    addr: Addr(i),
                    key: i,
                    power: 1,
                })
                .collect(),
        )
    }
}
impl mt::ValidatorSet<Mc> for Validators {
    fn count(&self) -> usize {
        self.0.len()
    }
    fn total_voting_power(&self) -> VotingPower {
        self.0.iter().map(|v| v.power).sum()
    }
    fn get_by_address(&self, address: &Addr) -> Option<&Validator> {
        self.0.iter().find(|v| &v.addr == address)
    }
    fn get_by_index(&self, index: usize) -> Option<&Validator> {
        self.0.get(index)
    }
}

/// Placeholder scheme. The signature is the signer's address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoCrypto;
impl SigningScheme for NoCrypto {
    type DecodingError = &'static str;
    type Signature = u8;
    type PublicKey = u8;
    type PrivateKey = u8;
    fn decode_signature(bytes: &[u8]) -> Result<u8, &'static str> {
        bytes.first().copied().ok_or("empty signature")
    }
    fn encode_signature(signature: &u8) -> Vec<u8> {
        vec![*signature]
    }
    fn decode_public_key(bytes: &[u8]) -> Result<u8, &'static str> {
        bytes.first().copied().ok_or("empty public key")
    }
    fn encode_public_key(public_key: &u8) -> Vec<u8> {
        vec![*public_key]
    }
}

/// The model-checking context. It is stateless.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Mc;

/// Round-robin over the validator set, the rule in Malachite's own test context
/// (`code/crates/test/src/context.rs`): index `(height - 1 + round) mod n`.
pub fn proposer_index(n: u8, round: u32) -> u8 {
    ((HEIGHT.0 - 1 + u64::from(round)) % u64::from(n)) as u8
}

impl Context for Mc {
    type Address = Addr;
    type Height = Ht;
    type ProposalPart = Part;
    type Proposal = Proposal;
    type Validator = Validator;
    type ValidatorSet = Validators;
    type Timeouts = LinearTimeouts;
    type Value = Val;
    type Vote = Vote;
    type Extension = ();
    type SigningScheme = NoCrypto;

    fn select_proposer<'a>(
        &self,
        validator_set: &'a Validators,
        height: Ht,
        round: Round,
    ) -> &'a Validator {
        let n = validator_set.0.len() as u64;
        let round = round.as_u32().expect("proposer of a defined round");
        &validator_set.0[((height.0 - 1 + u64::from(round)) % n) as usize]
    }

    fn new_proposal(
        &self,
        height: Ht,
        round: Round,
        value: Val,
        pol_round: Round,
        address: Addr,
    ) -> Proposal {
        Proposal {
            height,
            round,
            value,
            pol_round,
            addr: address,
        }
    }

    fn new_prevote(
        &self,
        height: Ht,
        round: Round,
        value_id: NilOrVal<Val>,
        address: Addr,
    ) -> Vote {
        Vote {
            typ: VoteType::Prevote,
            height,
            round,
            value: value_id,
            addr: address,
            ext: None,
        }
    }

    fn new_precommit(
        &self,
        height: Ht,
        round: Round,
        value_id: NilOrVal<Val>,
        address: Addr,
    ) -> Vote {
        Vote {
            typ: VoteType::Precommit,
            height,
            round,
            value: value_id,
            addr: address,
            ext: None,
        }
    }
}

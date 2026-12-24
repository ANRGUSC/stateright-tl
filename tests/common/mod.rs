use stateright::{Model, Property, Specification};
#[derive(Clone)]
pub struct Net(pub Vec<u8>, pub Vec<(u8, u8)>, pub Option<u8>);
impl Model for Net {
    type State = u8;
    type Action = u8;
    fn init_states(&self) -> Vec<u8> {
        self.0.clone()
    }
    fn actions(&self, s: &u8, out: &mut Vec<u8>) {
        out.extend(self.1.iter().filter(|e| e.0 == *s).map(|e| e.1))
    }
    fn next_state(&self, _: &u8, a: u8) -> Option<u8> {
        (a != 255).then_some(a)
    }
    fn within_boundary(&self, s: &u8) -> bool {
        self.2 != Some(*s)
    }
}
#[allow(dead_code)]
pub const HIT: Specification<'static, 'static, u8, u8> =
    Specification::new(&[Property::eventually("hit", &|s| *s == 1)]);

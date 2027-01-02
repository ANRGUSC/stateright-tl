# What does an epistemic check add?

Consider a finite transition system with initial states and reachable set R.
Totalize deadlocks with self-loops. Use all executions, without fairness
filtering. An agent i observes a specified projection o_i of the **current**
state. If time or history matters, include it explicitly. Write s ~i t when
o_i(s) = o_i(t). Then K_i p holds at s iff p holds throughout its class in R.
E_H p requires K_i p for each member of a nonempty group H. C_H p requires p
throughout the connected component using any member's equivalence edges.

## 1. Separation even with a fixed, visible observation map

Use two Boolean atoms ready and p. Every model starts in r with both false.
After one transition the system stays forever in a ready state, either
a with p true or b with p false. Model A offers only a, B only b, and U both.
Each agent observes only ready. LTL can see **both** atoms.

**Pointwise.** Along r,a,a,... the word in A and U is identical. At a,
K_i p holds in A and fails in U because of b. Every LTL formula, including
one with next, has the same truth value at the same position of identical
words by structural induction. Thus no uniform LTL formula defines this
pointwise query. The same argument works for E_H and C_H.

**Whole models.** Consider the requirement that whenever ready, i knows
whether p holds.

```text
G (ready -> (K_i p OR K_i (NOT p)))
```

A and B each satisfy it. U fails on both branches. Under universal LTL model
checking, a formula that holds on every word of A and every word of B holds
on every word of U, since its language is their union. Contradiction. This
also separates eventual knowledge of the Boolean value, replacing the outer
guarded invariant by F of the disjunction. Replacing both K operators by E
or C gives eventual shared or common knowledge of the value. Deterministic
monitors initialized and updated solely from each word preserve the union
argument. A monitor supplied with model-wide information need not.

**Identical languages.** Keep U but let i also observe p. The words are
unchanged and i now knows the value when ready. This variant illustrates the
importance of declaring observations. It allows the map to vary, whereas
the union proof fixes it.

## 2. A negative control for mutation studies

For an invariant over R, suppose guard g is constant within each i-class.
Then

```text
G (g -> p)   iff   G (g -> K_i p).
```

Indeed, if g holds at s then it holds at every indistinguishable t. The left
invariant forces p at every such t. Conversely, s itself is an alternative.
This is the state-guard form of the knowledge of preconditions principle [1].
A scheduler-selected transition event may fail the guard assumption. With
g true at a alone in U, the left check passes and the right fails.

If g is local to every group member, it propagates along every edge of a
component and the equivalence extends to C_H. In particular, globally
invariant agreement is automatically common knowledge under this model.
For an informative experiment, ask whether agents know **which** value was
chosen by a deadline, or whether a decision is possible from their views.
Report stronger requirements separately from equivalent checks.

## 3. Exact diagnostics

For a Boolean target p, a deterministic local rule computing p everywhere
exists iff no same-view pair disagrees on p. Necessity follows from equal
inputs. For sufficiency assign each observed view its unique target value.
A mixed class gives two reachable witnesses. Only a task requiring distinct
outputs on that pair makes it an impossibility witness for the task.

With a fixed graph and a menu of candidate observation fields, associate
to each conflicting pair the set of fields on which it differs. An added
field set restores exact decidability iff it intersects every such set,
by the same criterion on refined views. An empty difference set certifies
that the menu is insufficient. For small menus, enumerate subsets by size
to certify a minimum. Recheck reachability if a repair changes behavior.

For common knowledge, link each state to one representative per agent-view
class. Each such star connects exactly the same class as a clique, hence
preserves union connectivity [2]. A path to a false state explains failure.
Positive answers on incomplete exploration can be invalidated by new states.

## Prior work and scope

These are elementary controls for an implementation study. No novelty or
formula-size lower bound is claimed. Multi-trace comparison is established
in hyperlogic [3]. Results for synchronous perfect recall [4] use different
observations from the current-view semantics here.

1. Yoram Moses, [Relating Knowledge and Coordinated Action](https://arxiv.org/abs/1606.07525).
2. Joseph Halpern and Yoram Moses, [Knowledge and Common Knowledge in a Distributed Environment](https://arxiv.org/abs/cs/0006009).
3. Michael Clarkson et al., [Temporal Logics for Hyperproperties](https://software.imdea.org/~cesar/publication/2014-clarkson14temporal/).
4. Laura Bozzelli, Bastien Maubert and Sophie Pinchinat, [Unifying Hyper and Epistemic Temporal Logic](https://arxiv.org/abs/1409.2711).

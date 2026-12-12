-- Append to Certificate.lean. Each edge lists the recurrence obligations
-- that it visits. No SCC algorithm enters the trusted base.
namespace Certificate

structure Product where
  count : Nat
  rows : List (List (Nat × List Nat))

def Product.out (g : Product) (s : Nat) := g.rows[s]?.getD []

def rejects (g : Product) (rank miss : Nat → Nat) : Bool :=
  (List.range g.rows.length).all fun s =>
    (g.out s).all fun e =>
      decide (e.1 < g.rows.length) && (decide (rank e.1 < rank s) ||
      (rank e.1 == rank s && decide (miss (rank s) < g.count) &&
        !e.2.contains (miss (rank s))))

def Accepting (g : Product) (x : Nat → Nat) (labels : Nat → List Nat) : Prop :=
  x 0 < g.rows.length ∧
  (∀ i, (x (i+1),labels i) ∈ g.out (x i)) ∧
  (∀ c, c < g.count → ∀ i, ∃ j, i ≤ j ∧ c ∈ labels j)

theorem noAccept {g : Product} {rank miss : Nat → Nat}
    (ok : rejects g rank miss) (x : Nat → Nat) (labels : Nat → List Nat) :
    ¬ Accepting g x labels := by
  simp [rejects, List.all_eq_true] at ok
  rintro ⟨init,step,hits⟩
  have bounded : ∀ i, x i < g.rows.length := by
    intro i
    induction i with
    | zero => exact init
    | succ i ih => exact (ok _ ih _ _ (step i)).1
  have rule := fun i => (ok _ (bounded i) _ _ (step i)).2
  have mono : ∀ i, rank (x (i+1)) ≤ rank (x i) := by
    intro i
    rcases rule i with lt | ⟨⟨eq,_⟩,_⟩
    · exact Nat.le_of_lt lt
    · exact Nat.le_of_eq eq
  obtain ⟨k,flat⟩ := stabilizes (fun i => rank (x i)) mono
  have absent : ∀ i, k ≤ i →
      miss (rank (x k)) < g.count ∧ miss (rank (x k)) ∉ labels i := by
    intro i hi
    have h₁ := flat i hi
    have h₂ := flat (i+1) (Nat.le_succ_of_le hi)
    rcases rule i with lt | ⟨⟨_,valid⟩,none⟩
    · omega
    · rw [← h₁]
      exact ⟨valid,none⟩
  obtain ⟨j,hj,hit⟩ := hits _ (absent k (Nat.le_refl _)).1 k
  exact (absent j hj).2 hit

end Certificate

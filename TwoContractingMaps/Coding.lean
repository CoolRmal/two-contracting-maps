module

public import TwoContractingMaps.Basic

@[expose] public section

open Set Function Filter Topology

namespace TwoContractingMaps

def push (b : Bool) (a : Code) : Code
  | 0 => b
  | n + 1 => a n

def drop (a : Code) (n : ℕ) := a (n + 1)

theorem push_drop (a : Code) : push (a 0) (drop a) = a := by
  funext n
  cases n <;> rfl

theorem continuous_push (b : Bool) : Continuous (push b) := by
  apply continuous_pi
  intro n
  cases n with
  | zero => exact continuous_const
  | succ n => exact continuous_apply n

structure Coding (X : Type*) [MetricSpace X] [MeasurableSpace X] where
  π : Code → X
  s : X → Code
  cont : Continuous π
  meas : Measurable s
  right : ∀ x, π (s x) = x
  add : ∀ b x, push b (s x) ∈ range s
  del : ∀ x, drop (s x) ∈ range s

namespace Coding

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (c : Coding X)

def act (b : Bool) (x : X) : X := c.π (push b (c.s x))

theorem read_act (b : Bool) (x : X) : c.s (c.act b x) = push b (c.s x) := by
  unfold act
  obtain ⟨y, hy⟩ := c.add b x
  rw [← hy, c.right]

theorem measurable_act [BorelSpace X] (b : Bool) : Measurable (c.act b) :=
  c.cont.measurable.comp ((continuous_push b).measurable.comp c.meas)

theorem injective_act (b : Bool) : Injective (c.act b) := by
  intro x y h
  have e := congrArg c.s h
  rw [c.read_act, c.read_act] at e
  have he : c.s x = c.s y := congrArg drop e
  exact (show LeftInverse c.π c.s from c.right).injective he

theorem disjoint_act : Disjoint (range (c.act false)) (range (c.act true)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  have e := congrArg c.s h
  rw [c.read_act, c.read_act] at e
  exact Bool.noConfusion (show true = false from congrFun e 0)

theorem cover_act : range (c.act false) ∪ range (c.act true) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨y, hy⟩ := c.del x
  have e : c.act (c.s x 0) y = x := by
    unfold act
    rw [hy, push_drop, c.right]
  cases h : c.s x 0 with
  | false => exact Or.inl ⟨y, h ▸ e⟩
  | true => exact Or.inr ⟨y, h ▸ e⟩

theorem agree (w : List Bool) (x y : X) :
    ∀ i < w.length, c.s (w.foldr c.act x) i = c.s (w.foldr c.act y) i := by
  induction w with
  | nil => simp
  | cons b w ih =>
    intro i hi
    simp only [List.foldr_cons, read_act]
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

noncomputable local instance codeMetric : MetricSpace Code := PiNat.metricSpaceOfDiscreteUniformity (fun _ => rfl)
theorem shrink (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ w : List Bool, N ≤ w.length →
      Metric.diam (range (fun x : X => w.foldr c.act x)) < ε := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (α := Code) (β := X) (f := c.π) c.cont) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun w hw => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply Metric.diam_le_of_forall_dist_le (half_pos hε).le
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have h := hu (a := c.s (w.foldr c.act x)) (b := c.s (w.foldr c.act y))
    (lt_of_le_of_lt (PiNat.mem_cylinder_iff_dist_le.mp
      (PiNat.mem_cylinder_iff.mpr fun i hi => c.agree w x y i (hi.trans_le hw))) hN)
  rw [c.right, c.right] at h
  exact h.le

end Coding

end TwoContractingMaps

module

public import TwoContractingMaps.Copies

public section

open Set Function Filter Topology

namespace TwoContractingMaps

open PiNat

variable {T : Set Code}

theorem stable_length (ht : IsClosed T) (hn : T.Nonempty) {x y : Code}
    (hx : x ∉ T) (hy : y ∉ T) (h : y ∈ cylinder x (longestPrefix x T + 1)) :
    longestPrefix y T = longestPrefix x T := by
  have upper {a b : Code} (ha : a ∉ T) (e : b ∈ cylinder a (longestPrefix a T + 1)) :
      longestPrefix b T ≤ longestPrefix a T := by
    by_contra! lt
    obtain ⟨z,hz,hz'⟩ := inter_cylinder_longestPrefix_nonempty ht hn b
    apply disjoint_left.mp (disjoint_cylinder_of_longestPrefix_lt ht ha (Nat.lt_succ_self _)) hz
    rw [← mem_cylinder_iff_eq.mp e]
    exact cylinder_anti b lt hz'
  have le := upper hx h
  exact le.antisymm (upper hy ((mem_cylinder_comm _ _ _).mp (cylinder_anti x (Nat.succ_le_succ le) h)))

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]

/-- Keep the prescribed values on T. On a complementary cylinder, use a
Cantor copy near the value at a representative of its parent cylinder. -/
theorem extend_injective (hX : Perfect (univ : Set X)) (ht : IsClosed T) (hn : T.Nonempty)
    (p : Code → X) (hp : Continuous p) :
    ∃ g : Code → X, Continuous g ∧ EqOn g p T ∧ InjOn g Tᶜ := by
  classical
  let key (x : Code) := res x (longestPrefix x T)
  let rep := invFun key
  have close (x : Code) : rep (key x) ∈ cylinder x (longestPrefix x T) := by
    have e : key (rep (key x)) = key x := invFun_eq ⟨x,rfl⟩
    have le := congrArg List.length e
    simp only [key,res_length] at le
    rw [cylinder_eq_res]
    change res _ _ = _
    unfold key at e
    simp only [key] at le ⊢
    rw [le] at e
    exact e
  let U (w : List Bool) := Metric.ball (p (rep w)) ((1 / 2 : ℝ) ^ w.length)
  obtain ⟨f,hf,hsub,hi⟩ := disjoint_copies hX U (fun _ => Metric.isOpen_ball)
    (fun _ => ⟨_, Metric.mem_ball_self (by positivity)⟩)
  let g := fun x => if x ∈ T then p x else f (key x) x
  have eq : EqOn g p T := fun x hx => ite_eq_left hx
  refine ⟨g, continuous_iff_continuousAt.mpr ?_, eq, ?_⟩
  · intro x
    by_cases hx : x ∈ T
    · apply Metric.continuousAt_iff'.mpr
      intro ε he
      obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one (half_pos he) (by norm_num : (1/2 : ℝ) < 1)
      have hsmall := Metric.continuousAt_iff'.mp (hp.continuousAt (x := x)) _ (half_pos he)
      obtain ⟨_,⟨z,m,rfl⟩,hz,hs⟩ :=
        (isTopologicalBasis_cylinders (fun _ => Bool)).mem_nhds_iff.mp hsmall
      rw [← mem_cylinder_iff_eq.mp hz] at hs
      rw [eq hx]
      filter_upwards [(isOpen_cylinder (fun _ => Bool) x (max n m)).mem_nhds
        (self_mem_cylinder _ _)] with y hy
      by_cases hyt : y ∈ T
      · rw [eq hyt]
        exact lt_trans (hs (cylinder_anti x (le_max_right _ _) hy)) (half_lt_self he)
      have hL := ((mem_cylinder_iff_le_firstDiff (ne_of_mem_of_not_mem hx hyt).symm _).mp hy).trans
        (firstDiff_le_longestPrefix ht hyt hx)
      have hc : rep (key y) ∈ cylinder x m := by
        apply cylinder_anti x (le_max_right n m)
        rw [← mem_cylinder_iff_eq.mp hy]
        exact cylinder_anti y hL (close y)
      have near := Metric.mem_ball.mp (hsub (key y) (mem_range_self y))
      have len : n ≤ (key y).length := by
        rw [show key y = res y (longestPrefix y T) from rfl,res_length]
        exact (le_max_left _ _).trans hL
      have lt := near.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) len)
      rw [show g y = f (key y) y from ite_eq_right hyt]
      exact lt_of_le_of_lt (dist_triangle _ (p (rep (key y))) _)
        (add_halves ε ▸ add_lt_add (lt.trans hn') (show dist (p (rep (key y))) (p x) < ε / 2 from hs hc))
    · apply (hf (key x)).continuousAt.congr_of_eventuallyEq
      filter_upwards [ht.isOpen_compl.mem_nhds hx,
        (isOpen_cylinder (fun _ => Bool) x (longestPrefix x T + 1)).mem_nhds
          (self_mem_cylinder _ _)] with y hy h
      have e : key y = key x := by
        unfold key
        rw [stable_length ht hn hx hy h]
        have r := cylinder_anti x (Nat.le_succ _) h
        rw [cylinder_eq_res] at r
        exact r
      simp only [g, ite_eq_right (show y ∉ T from hy), e]
  · intro a ha b hb e
    simp only [g, ite_eq_right (show a ∉ T from ha), ite_eq_right (show b ∉ T from hb)] at e
    exact (hi _ _ _ _ e).2

end TwoContractingMaps

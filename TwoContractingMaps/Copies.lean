module

public import TwoContractingMaps.Basic

public section

open Set Function Filter Topology

namespace TwoContractingMaps

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Use odd coordinates to avoid a prescribed sequence. -/
theorem copy_avoiding (hX : Perfect (univ : Set X)) (d : ℕ → X)
    (U : Set X) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ f : Code → X, Continuous f ∧ Injective f ∧ range f ⊆ U ∧ ∀ i, d i ∉ range f := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨K,hK,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hx)
  obtain ⟨hp,hn⟩ := hX.closure_nhds_inter x (mem_univ x) (mem_interior_iff_mem_nhds.mpr hK)
    isOpen_interior
  obtain ⟨g,hg,hc,hi⟩ := hp.exists_nat_bool_injection hn
  let e : Code → Code := fun a n =>
    if n % 2 = 0 then a (n/2) else !(invFun g (d (n/2)) n)
  have ec : Continuous e := by
    apply continuous_pi
    intro n
    dsimp [e]
    split <;> first | exact continuous_const | exact continuous_apply _
  have ei : Injective e := by
    intro a b eq
    funext i
    simpa [e] using congrFun eq (2*i)
  refine ⟨g ∘ e,hc.comp ec,hi.comp ei,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact hsub (closure_minimal (inter_subset_left.trans interior_subset) hcl
      (hg (mem_range_self (e a))))
  · rintro i ⟨a,ha⟩
    change g (e a) = d i at ha
    have eq := congrFun ((leftInverse_invFun hi) (e a)) (2*i+1)
    rw [ha] at eq
    simp [e,show (2*i+1)%2 = 1 by omega, show (2*i+1)/2 = i by omega] at eq

/-- Place disjoint Cantor copies inside a countable family of open sets.
They all avoid one dense sequence, so every finite union leaves room. -/
theorem disjoint_copies [Nonempty X] (hX : Perfect (univ : Set X))
    {I : Type} [Countable I] [Nonempty I] (U : I → Set X)
    (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ f : I → Code → X, (∀ i, Continuous (f i)) ∧ (∀ i, range (f i) ⊆ U i) ∧
      ∀ i j a b, f i a = f j b → i = j ∧ a = b := by
  classical
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq X
  let P := {g : Code → X // Continuous g ∧ Injective g ∧ ∀ i, d i ∉ range g}
  obtain ⟨u,hu⟩ := Countable.exists_injective_nat I
  let v := invFun u
  have step (n : ℕ) (prev : ∀ m : ℕ, m < n → P) :
      ∃ g : P, range g.val ⊆ U (v n) ∧ ∀ m (hm : m < n), Disjoint (range g.val) (range (prev m hm).val) := by
    let K := ⋃ m : Fin n, range (prev m m.isLt).val
    have hk : IsClosed K := isClosed_iUnion_of_finite fun m =>
      (isCompact_range (prev m m.isLt).property.1).isClosed
    obtain ⟨k,hk'⟩ := hd.exists_mem_open (ho (v n)) (hne (v n))
    have hn : d k ∉ K := by
      intro h
      obtain ⟨m,hm⟩ := mem_iUnion.mp h
      exact (prev m m.isLt).property.2.2 k hm
    obtain ⟨g,hc,hi,hg,ha⟩ := copy_avoiding hX d _ ((ho (v n)).sdiff hk) ⟨d k,hk',hn⟩
    exact ⟨⟨g,hc,hi,ha⟩,fun _ h => (hg h).1,fun m hm =>
      disjoint_left.mpr fun _ h h' => (hg h).2 (mem_iUnion.mpr ⟨⟨m,hm⟩,h'⟩)⟩
  let F : ℕ → P := Nat.strongRec (motive := fun _ => P) fun n p => (step n p).choose
  have spec (n : ℕ) : range (F n).val ⊆ U (v n) ∧
      ∀ m, m < n → Disjoint (range (F n).val) (range (F m).val) := by
    have eq : F n = (step n (fun m _ => F m)).choose := by
      unfold F
      rw [Nat.strongRec_eq]
    rw [eq]
    exact (step n (fun m _ => F m)).choose_spec
  refine ⟨fun i => (F (u i)).val,fun i => (F (u i)).property.1,fun i => ?_,?_⟩
  · simpa only [v,leftInverse_invFun hu i] using (spec (u i)).1
  intro i j a b h
  have e : i = j := by
    apply hu
    rcases lt_trichotomy (u i) (u j) with lt|eq|gt
    · exact False.elim (disjoint_left.mp ((spec (u j)).2 _ lt) ⟨b,h.symm⟩ ⟨a,rfl⟩)
    · exact eq
    · exact False.elim (disjoint_left.mp ((spec (u i)).2 _ gt) ⟨a,h⟩ ⟨b,rfl⟩)
  subst j
  exact ⟨rfl,(F (u i)).property.2.1 h⟩

end TwoContractingMaps

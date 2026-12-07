module

public import TwoContractingMaps.Saturation

public section

open Set Function Filter Topology

namespace TwoContractingMaps

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- At each stage we have a fresh Borel section. A class meeting the
distinguished set T has just one member there, and determines its stage. -/
theorem select_classes {T : Set Code} (ht : IsClosed T)
    (π : Code → X) (hc : Continuous π) (hi : InjOn π Tᶜ)
    (s : ℕ → X → Code) (hm : ∀ n, Measurable (s n))
    (hr : ∀ n x, π (s n x) = x)
    (unique : ∀ a ∈ T, ∀ n x, Tail a (s n x) → a = s n x)
    (stage : ∀ n m x y, Tail (s n x) (s m y) → n = m) :
    Nonempty (Coding X) := by
  classical
  let := polish_code
  let extra (n : ℕ) (Y : Set X) := π '' (sat (s n '' Y) \ T)
  have measurable_class (n : ℕ) {Y : Set X} (hy : MeasurableSet Y) :
      MeasurableSet (sat (s n '' Y)) :=
    measurable_sat (hy.image_of_measurable_injOn (hm n)
      (show LeftInverse π (s n) from hr n).injective.injOn)
  have me (n : ℕ) {Y : Set X} (hy : MeasurableSet Y) : MeasurableSet (extra n Y) :=
    ((measurable_class n hy).diff ht.measurableSet).image_of_measurable_injOn hc.measurable
      (hi.mono fun _ h => h.2)
  have different {n m : ℕ} {A B : Set X} {z : X}
      (h : z ∈ extra n A) (g : z ∈ extra m B) : n = m := by
    obtain ⟨a,⟨⟨_,⟨x,_,rfl⟩,ha⟩,hat⟩,rfl⟩ := h
    obtain ⟨b,⟨⟨_,⟨y,_,rfl⟩,hb⟩,hbt⟩,he⟩ := g
    have eq := hi hbt hat he
    subst b
    exact stage n m x y (ha.symm.trans hb)
  let Y : ℕ → Set X := Nat.rec (⋃ n, extra n univ)ᶜ (fun n A => extra n univ \ extra n A)
  have my (n : ℕ) : MeasurableSet (Y n) := by
    induction n with
    | zero => exact (MeasurableSet.iUnion fun i => me i MeasurableSet.univ).compl
    | succ n ih => exact (me n MeasurableSet.univ).diff (me n ih)
  have initial {x : X} (h : x ∈ Y 0) {m : ℕ} {A : Set X} (g : x ∈ extra m A) : False := by
    obtain ⟨a,⟨⟨_,⟨y,_,rfl⟩,ha⟩,hat⟩,e⟩ := g
    exact h (mem_iUnion.mpr ⟨m,a,⟨⟨_,⟨y,mem_univ _,rfl⟩,ha⟩,hat⟩,e⟩)
  have separate {n m : ℕ} {x : X} (h : x ∈ Y n) (g : x ∈ extra m (Y m)) : False := by
    cases n with
    | zero => exact initial h g
    | succ k =>
      change x ∈ extra k univ \ extra k (Y k) at h
      have e := different h.1 g
      subst m
      exact h.2 g
  have same {n m : ℕ} {x : X} (h : x ∈ Y n) (g : x ∈ Y m) : n = m := by
    cases n <;> cases m
    · rfl
    · exact (initial h g.1).elim
    · exact (initial g h.1).elim
    · exact congrArg Nat.succ (different h.1 g.1)
  let D := ⋃ n, sat (s n '' Y n)
  have desc (a : Code) : a ∈ D ↔ ∃ n, ∃ x ∈ Y n, Tail a (s n x) := by
    constructor
    · intro h
      obtain ⟨n,_,⟨x,hx,rfl⟩,htail⟩ := mem_iUnion.mp h
      exact ⟨n,x,hx,htail⟩
    · rintro ⟨n,x,hx,h⟩
      exact mem_iUnion.mpr ⟨n,_,⟨x,hx,rfl⟩,h⟩
  have primary {a : Code} (ha : a ∈ D) (h : a ∈ T) :
      ∃ n, π a ∈ Y n ∧ a = s n (π a) := by
    obtain ⟨n,x,hx,g⟩ := (desc a).mp ha
    rw [unique a h n x g,hr]
    exact ⟨n,hx,rfl⟩
  have secondary {a : Code} (ha : a ∈ D) (h : a ∉ T) :
      ∃ n, π a ∈ extra n (Y n) := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp ha
    exact ⟨n,a,⟨hn,h⟩,rfl⟩
  refine coding_of_bijective hc (D := D) (MeasurableSet.iUnion fun n => measurable_class n (my n))
    ?_ ?_ ?_
  · intro a ha b hb e
    by_cases h : a ∈ T
    · obtain ⟨n,hn,ea⟩ := primary ha h
      rw [e] at hn ea
      by_cases k : b ∈ T
      · obtain ⟨m,hmm,eb⟩ := primary hb k
        rw [same hn hmm] at ea
        exact ea.trans eb.symm
      · obtain ⟨m,hmm⟩ := secondary hb k
        exact (separate hn hmm).elim
    · by_cases k : b ∈ T
      · obtain ⟨m,hmm⟩ := secondary ha h
        obtain ⟨n,hn,_⟩ := primary hb k
        rw [e] at hmm
        exact (separate hn hmm).elim
      · exact hi h k e
  · intro x
    have seed (n : ℕ) (h : x ∈ Y n) : ∃ a ∈ D, π a = x :=
      ⟨s n x,(desc _).mpr ⟨n,x,h,Tail.refl _⟩,hr n x⟩
    by_cases h : x ∈ ⋃ n, extra n univ
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      by_cases g : x ∈ extra n (Y n)
      · obtain ⟨a,⟨ha,_⟩,e⟩ := g
        exact ⟨a,mem_iUnion.mpr ⟨n,ha⟩,e⟩
      · exact seed (n+1) ⟨hn,g⟩
    · exact seed 0 h
  · intro a ha b h
    obtain ⟨n,x,hx,g⟩ := (desc _).mp ha
    exact (desc _).mpr ⟨n,x,hx,h.trans g⟩

end TwoContractingMaps

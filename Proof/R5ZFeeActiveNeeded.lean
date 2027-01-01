import R5ZFeeActiveJoint
/-! 原词回读的必要条件。价表读到的旧名必须就是第二记录父。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}
variable {y z L X : ℕ}

theorem named_public (p : absName A m v i = some n) : n/2 ≤ m ∧ (publicAt A (n/2) ∨ n/2 = m) := by
  rw [absName,bodyNumber] at p
  split at p
  · cases t : (bodyNames A m (i-1)).getLast? with
    | none => rw [t] at p;contradiction
    | some j =>
      rw [t,Option.map_some,Option.some.injEq] at p
      have k : n/2 = j := by split at p <;> omega
      rw [k]
      obtain ⟨L,f⟩ := List.getLast?_eq_some_iff.mp t
      have y : j ∈ bodyNames A m (i-1) := by rw [f];simp
      rcases List.mem_append.mp (List.mem_filter.mp y).1 with r|r
      · exact ⟨(path_mem.mp r).1.le,.inl (public_in_path r)⟩
      obtain rfl := List.mem_singleton.mp r;exact ⟨le_rfl,.inr rfl⟩
  contradiction

theorem gap_none (p : records A i = entry u ground :: entry k h :: T) (l : 2 ≤ k) (a : i < v)
    (W : Word) (e : moveWord 2 (u-2) W = rows A i v) : False := by
  have y := (pair p).2.2
  have z : records A i ∈ moveWord 2 (u-2) W := by rw [e,rows_cons a];exact List.mem_cons_self
  obtain ⟨Z,_,f⟩ := List.mem_map.mp z
  have b : entry k h ∈ Z.map (moved 2 (u-2)) := by rw [f,p];simp
  obtain ⟨t,_,w⟩ := List.mem_map.mp b
  have t0 : push 2 (u-2) (ofLex t).1 = k := congrArg (fun a : Item => (ofLex a).1) w
  unfold push at t0;split at t0 <;> omega

theorem code_root (y : k < u) (i : ℕ) : original.coding u i k u = k+1 := by
  simp only [Atlas.coding,Function.comp_apply,Atlas.extend,original,id_eq,compact,if_neg y.not_ge,if_true];split <;> omega

theorem recorded (o : A.Ordered) (a : Actual A original) (s : Site A m u v) (r : Direct A u i)
    (b : i < v) (p : records A i = entry u ground :: entry k h :: T) (l : 2 ≤ k) :
    publicAt A k ∨ k = m := by
  have e := (a s r b).2
  obtain ⟨f,g,c⟩ := s
  have old := c.source.direct.1.left.trans (c.first o)
  cases t : absName A m v i with
  | none =>
    rw [t] at e
    exact (gap_none p l b _ e.2).elim
  | some n =>
    rw [t] at e
    obtain ⟨j,_,w,z,U,V,_,_,root,_⟩ := e
    obtain ⟨y,name⟩ := named_public t
    have u0 := (pair p).2.2
    have s0 : Stem A u i j k := ⟨w,l,u0,r,((has (entry u ground)).mp (by rw [p];simp)).bit,_,_,p⟩
    change (ofLex (original.read A i)).1 = _ at root
    rw [s0.read,Atlas.tree,rows_cons w.nonempty,rename,List.map_cons,splitAt,ofLex_toLex,
      rename,List.map_cons] at root
    have eq := (List.cons.inj root).1
    rw [p,List.map_cons,List.map_cons] at eq
    have c0 : original.coding u i k u = original.coding u i (n/2) u :=
      congrArg (fun a : Item => (ofLex a).1) (List.cons.inj eq).1
    rw [code_root u0,code_root (y.trans_lt old)] at c0
    rwa [Nat.succ.inj c0]

theorem direct_record (p : records A i = entry u h :: T) : Direct A u i := by
  refine ⟨⟨_,((has (entry u h)).mp (by rw [p];exact List.mem_cons_self)).bit⟩,?_⟩
  rintro j ⟨g,w⟩
  obtain ⟨z,m,k,_⟩ := cell_above w
  have s := Outer.sorted A i
  rw [p] at m s
  have l : z ≤ entry u h := (List.mem_cons.mp m).elim Eq.le (fun y => ((List.pairwise_cons.mp s).1 _ y).le)
  exact k.trans ((Prod.Lex.le_iff.mp l).elim le_of_lt (fun t => t.1.le))

theorem obstruction (o : A.Ordered) (issuer : records A f = [entry m H]) (pos : 0 < H.deg)
    (copy : records A (f+1) = mirror f m H)
    (root : records A (f+2) = entry (f+1) ground :: entry k h :: T) (l : 2 < k) (b : k < m)
    (old : ¬ publicAt A m) (bad : ¬ A publicRow 2 k) : ¬ Inactive A ∧ ¬ Actual A original := by
  have a : RecAt (col A f) H m := (has (entry m H)).mp (by rw [issuer];simp)
  have p : Issuer A f m H := by
    refine ⟨direct_record issuer,⟨⟨a.bit,fun ⦃_⦄ w => le_of_not_gt fun e => (a.later e w).ne rfl⟩,?_⟩,pos⟩
    intro i g w
    obtain ⟨t,u,_,y⟩ := cell_above w
    rw [issuer] at u
    obtain rfl := List.mem_singleton.mp u;exact y
  have d := direct_record root
  have t : after A f < limit f m H := by
    apply (test_two (Table.bound d.1.choose_spec) m H).mpr
    exact .inr ⟨copy,by rw [root,signal];exact List.Lex.cons (.rel (Prod.Lex.lt_iff.mpr (.inl b)))⟩
  obtain ⟨v,c⟩ := mirror_site o p t copy
  have r := (((c.range o).span _).mp d.1).2
  exact ⟨fun e => bad (e c.site old d r root l),fun e =>
    bad (((recorded o e c.site d r root l.le).resolve_right b.ne).resolve_left l.ne')⟩
end
end R5Z.Fee.Pieces.Forest.Active

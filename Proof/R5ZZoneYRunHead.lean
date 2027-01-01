import R5ZZoneYRunRename
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZZoneYRun
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec
variable {p : Bool} {m n x : ℕ} {pre w u v t r : Word} {ds ys : Blocks}
open OmegaY.Normalization OmegaY.Expansion
variable {g : Zones}

def treeHead : Word → Word
  | [] => []
  | d :: t => d :: t.takeWhile (· > 2*d-2)

def HeadShape (w : Word) := ∃ t, w = 4 :: t ∧ Above 6 t

def RealHead (w : Word) := R5ZYZone.Internal w ∧ HeadShape w

theorem tree_head (h : R5ZYZone.Internal w) : RealHead (treeHead w) := by
  obtain ⟨⟨v,rfl,_⟩,s,k,q⟩ := h
  let t := v.takeWhile (· > 6)
  have b : Above 6 t := above_take _ _
  have d : Double (4 :: t) := ⟨t,rfl,fun i m => lt_trans (by decide) (b i m)⟩
  have e : s.val = fullHead (4 :: t) ++ v.dropWhile (· > 6) := by
    simp [k,fullHead,t]
  refine ⟨⟨d,Dynamics.take s (fullHead (4 :: t)).length,?_,?_⟩,t,rfl,b⟩
  · change s.val.take (fullHead (4 :: t)).length = fullHead (4 :: t)
    rw [e,List.take_left]
  rw [Scale.code_take];exact R5ZYZone.trim_local q _

theorem from_entry {s : Dynamics.Expr} (e : Epsilon s) (a : Entry s ds) (m : w ∈ ds) :
    RealHead (treeHead w) ∧ Native Y (names (treeHead w)) ∧
    install (extractZones (fullHead (treeHead w))) = fullHead (treeHead w) ∧
    install (extractZones (treeHead w) true) true = treeHead w := by
  have h := tree_head (R5ZYZone.member_internal (entry_spec e a).2.2.2 m)
  exact ⟨h,native_names h.1,install_ordinary h.1,install_promoted h.1⟩

theorem above_append {m : ℕ} : Above m (u ++ t) ↔ Above m u ∧ Above m t := by
  unfold Above;exact List.forall_mem_append

theorem no_five (h : Above 6 t) : 5 ∉ t := by intro q;have := h _ q;omega

theorem Legal.high (a : Legal p pre g) (c : 5 ∉ pre) (h : Above 6 (render g))
    (f : Fits g ys) : Above 6 (render (refill g ys)) := by
  induction a generalizing ys with
  | nil => simp [render,Above,refill]
  | @keep pre g x m _ _ _ ih =>
    have k := h x List.mem_cons_self
    have b : 5 ∉ pre ++ [x] := by simp [c,show 5 ≠ x by omega]
    have z := ih b (fun _ l => h _ (.tail _ l)) f
    rw [refill_keep,render_keep];intro i e
    exact (List.mem_cons.mp e).elim (fun p => p.symm ▸ k) (z i)
  | @hole pre g m ds v a o _ _ ih =>
    rw [render_hole,above_append] at h
    have b : 5 ∉ pre ++ emit (.hole m ds v) := by simp [c,no_five h.1]
    obtain ⟨_,⟨t,w⟩,l,_⟩ := a.data
    have q := h.1 (leading m ds) (by rw [w];simp)
    have j : m ≠ 5 := by
      obtain ⟨_,u,r,z,_⟩ := List.find?_eq_some_iff_append.mp o
      rintro rfl;apply c;apply List.mem_reverse.mp;rw [z];simp
    have u : 6 ≤ m := by unfold limit at l;split at l <;> omega
    cases ys with
    | nil => exact False.elim f
    | cons y ys =>
      rw [fits_cons] at f
      have valid : Valid p m ds y := ⟨a.pieces,a.plain,f.1,fun d => mt (empty_iff f.1 m).mp (f.2.1 d)⟩
      change Above 6 (emit (.hole m ds y) ++ render (refill g ys))
      exact above_append.mpr ⟨fun _ g => u.trans_lt (valid.data.1 _ g),ih b h.2 f.2.2⟩

theorem keeps_head (a : RealHead w) (f : Fits (atHead p w) ys) : HeadShape (putHead p w ys) := by
  obtain ⟨g,e,h,k⟩ := actual a.1 p
  obtain ⟨t,r,b⟩ := a.2
  obtain rfl := (List.cons.inj (k.symm.trans r)).2
  rw [putHead,e];rw [e] at f
  exact ⟨_,rfl,h.high (by decide) b f⟩

theorem head_rename {f : Word → Option Word} (a : RealHead w)
    (k : Increasing Y.score Y.score (Used w f)) (h : rename f w = some t) : HeadShape t := by
  obtain ⟨e,n,_,_,_,_⟩ := renamed a.1 k h
  obtain ⟨ys,d,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Option.some.inj (e.symm.trans d)] at n
  have g (y) (m : y ∈ ys) : y ≠ [] := by
    obtain ⟨x,r,z⟩ := Table.memberRight (Table.map_iff.mp d) m
    exact (renamed_one a.1 k r z).2.1
  exact keeps_head (p:=false) a (fits_pos (Table.map_iff.mp d).length_eq n g)

end R5ZZoneYRun

import R5ZHistLocalClear
/-! 追溯更早转回的根在一份实高段中所作的查询。右界升到新坐标，截在第一次遇到的旧号。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem margin_retained (gap : Gap w 1 A R) (old : Margin R (move w 1 a) V)
    (done : Finish (A ++ [a]) (project w V) G) (ch : Limits (A ++ [a]).length G)
    (v : Place (A ++ [a]).length G B c H) (f : Aligned w B U) (y : Tied w (A ++ [a]).length B U c H)
    (z : Place ((A ++ [a]).length+1) V U (move w 1 c) J) (e : ReturnAt A.length a (A ++ [a] ++ B) c i) :
    J ≤ shift w 1 (shift A.length ((A ++ [a] ++ B).length-A.length) G) := by
  let T := R ++ [move w 1 a]
  have len : T.length = (A ++ [a]).length+1 := by simp [T,gap.len]
  have r := aligned_compatible T f
  have m := shield_light (i := i) ch v y (show w ≤ (A ++ [a]).length by have := gap.start;simp;omega) len
  have k := stack_return gap.start gap.len e
  have h : PhysBT.read (T ++ B.map (move w 1)) R.length = PhysBT.read (T ++ U) R.length := by
    rw [PhysBT.read,PhysBT.read,List.getElem?_append_left (by simp [T] : R.length < T.length),
      List.getElem?_append_left (by simp [T] : R.length < T.length)]
  have u := shield_exit r m h k.1
  have t : ReturnAt R.length (move w 1 a) (T ++ U) (move w 1 c) i :=
    ⟨u,by rw [← r.1];exact k.2⟩
  rw [← len] at z
  have upper := old _ _ _ i z t
  have sz : (T ++ U).length-R.length=(A ++ [a] ++ B).length-A.length := by simp [T,f.length_eq]
  change J ≤ shift R.length ((T ++ U).length-R.length) V at upper
  rw [sz,gap.len] at upper
  have g : V ≤ shift w 1 G := (project_le _ _ _).mp (done.elim Eq.ge Closes.ext)
  rw [← shift_square gap.start]
  exact upper.trans (shift_le_shift_D3 _ _ g)

theorem margin_origin (gap : Gap w 1 A R) (old : Margin R (move w 1 a) V)
    (done : Finish (A ++ [a]) (project w V) G) (ch : Limits (A ++ [a]).length G)
    (base : Host A a) (lo : forest (closeLevel A.length a) ≤ G) (se : Sealed (A ++ [a]) G)
    (cost : Front A.length G) (n : Rows (A ++ [a]).length G)
    (v : Place (A ++ [a]).length G B c H) (org : Origin w (A ++ [a]) V B c H)
    (e : ReturnAt A.length a (A ++ [a] ++ B) c i) :
    H ≤ shift A.length ((A ++ [a] ++ B).length-A.length) G := by
  induction org with
  | terminal y => exact clear_terminal base.ear lo cost n v e y
  | @retained B U c F J r y z u =>
    have p := (List.prefix_append A [a]).trans (List.prefix_append _ B)
    exact u _ (sealed_upper base.active se p c) (margin_retained gap old done ch v r y z e)
  | @copied P U a' c b F j made link _ ih =>
    let X := A ++ [a]
    have p : X ++ P ++ [a'] <+: X ++ (P ++ [a'] ++ U) ++ [c] := ⟨U ++ [c],by simp⟩
    have z := revisit_copy P X _ link v
    have sum := sound_prefix (column_sound base.sound n z) p
    have len := (List.getElem?_eq_some_iff.mp made).1
    have u := filled_copies U sum len
    have gt : A.length ≤ (X ++ P).length := by simp [X]
    have prior := ih z
    rw [← List.append_assoc (A ++ [a]),← List.append_assoc (A ++ [a]),← List.append_assoc (A ++ [a])] at e ⊢
    rw [← List.append_assoc (A ++ [a]),← List.append_assoc (A ++ [a])] at prior
    have k := prior (return_copy u gt e)
    change _ ≤ shift A.length ((filled (X ++ P) a' (j+1) U).length-A.length) G
    rw [u.len,← gap_comp _ gt u.size.le]
    exact shift_le_shift_D3 _ _ k

theorem project_margin (gap : Gap w 1 A R) (old : Margin R (move w 1 a) V) (form : Formed V)
    (done : Finish (A ++ [a]) (project w V) G) (ch : Limits (A ++ [a]).length G)
    (base : Host A a) (se : Sealed A (forest (a::G.cols))) (cost : Front A.length G)
    (n : Rows (A ++ [a]).length G) : Margin A a G := by
  have s := (seal_cons.mp se).2.2
  rw [unpack] at s
  have lo : forest (closeLevel A.length a) ≤ G := by
    cases se with
    | node l _ =>
      have y := (Agree.refl _).public_tail (by simp : A.length < (A ++ [a]).length) base.active G.cols
      rw [List.append_assoc] at y
      exact (closed_here l y).trans_eq (unpack _)
  intro B c H i v e
  have hi := gap.start
  exact margin_origin gap old done ch base lo s cost n v (survey (by simp;omega) form done _ _ _ v) e

end R5Z.HistLocal

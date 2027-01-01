import R5ZRaiseNativeBTInstall

/-! §3.3 实头的上层表、双裸词、反装及并册比较。 -/
set_option maxHeartbeats 2200000
namespace R5ZRaiseNativeBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZRaisedBT
open R5ZTreeBT (depth book raiseHead)
variable {d e y z h : Forest} {b : Book} {w : List Forest}

theorem native (r : Raised b d y) (u : RealHead d) :
    (∃ x : R5WReselectReview.Cut, y = x.val.val) ∧ Strong y ∧ R5ZPaste.check y = true := by
  have g := R5ZRaisedBT.local_iff.mp (r.local_iff.mpr (interior r u))
  exact ⟨R5ZPaste.check_iff.mp g,(r.strong u).1,g⟩

theorem read (r : Raised b d y) (u : RealHead d) :
    Installed b d (scanLetters y) ∧ joinLetters (scanLetters y) = y := by
  obtain ⟨v,k,t⟩ := r.read u (r.local_iff.mpr (interior r u))
  exact ⟨⟨v,t⟩,k⟩

theorem run (u : RealHead d) :
    ∃ y, raiseHead d = some y ∧ Interior y ∧ R5ZPaste.check y = true ∧
      word d = some (scanLetters y) ∧ encode d = some (scanLetters y) ∧
      Installed (book d) d (scanLetters y) ∧ joinLetters (scanLetters y) = y ∧
      decode (depth d) (book d) (scanLetters y) = some d := by
  obtain ⟨y,g,r⟩ := raise u.1
  have v := interior r u
  have t := encode_iff.mpr ⟨u,y,g,v,rfl⟩
  have j := read r u
  exact ⟨y,g,v,(native r u).2.2,by rw [word,g];rfl,t,j.1,j.2,(decoded t).2.2⟩

theorem domain : (∃ w, encode d = some w) ↔ RealHead d := by
  refine ⟨fun ⟨_,t⟩ => (encode_iff.mp t).1,fun u => ?_⟩
  obtain ⟨y,_,_,_,_,t,_⟩ := run u
  exact ⟨_,t⟩

theorem valid (u : RealHead d) (g : word d = some w) : Valid w := by
  obtain ⟨_,_,_,_,t,_,j,_⟩ := run u
  obtain rfl := Option.some.inj (t.symm.trans g)
  exact j.1

theorem calls_real (r : Raised b d y) (u : RealHead d) (m : Calls d (scanLetters y) h) :
    RealHead h := by
  rcases m with t|⟨_,k,t⟩
  · exact R5ZTreeBT.book_real u.1 t
  exact ((read r u).1.1.trees k).2 _ t

theorem joint_read (u : RealHead d) (v : RealHead e) (g : joint d e = some (y,z)) :
    Installed (common d e) d (scanLetters y) ∧ Installed (common d e) e (scanLetters z) ∧
    (d < e ↔ scanLetters y < scanLetters z) := by
  obtain ⟨a,c,t,p,q,_⟩ := joint_run u.1 v.1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (t.symm.trans g))
  exact joint_words u v g (interior p u) (interior q v)

theorem joint_total (u : RealHead d) (v : RealHead e) :
    ∃ y z, joint d e = some (y,z) ∧ Interior y ∧ Interior z ∧
      Installed (common d e) d (scanLetters y) ∧ Installed (common d e) e (scanLetters z) ∧
      (d < e ↔ scanLetters y < scanLetters z) := by
  obtain ⟨y,z,t,p,q,_⟩ := joint_run u.1 v.1
  exact ⟨y,z,t,interior p u,interior q v,joint_read u v t⟩

theorem high_read (u : RealHead d) (m : h ∈ (book d).high) (g : joint h d = some (y,z)) :
    scanLetters y < scanLetters z :=
  (joint_read (R5ZTreeBT.book_real u.1 m) u g).2.2.mp (high_lt u.1 m)
end R5ZRaiseNativeBT

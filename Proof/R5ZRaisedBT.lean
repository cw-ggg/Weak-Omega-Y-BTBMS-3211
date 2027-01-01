import R5ZRaisedBTBare
/-! §3.3 的共同词序、严格高名界、非自返递降和实际反译入口。 -/
set_option maxHeartbeats 2100000
namespace R5ZRaisedBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZTreeBT (depth book raiseHead tree)
open R5Z.Cantor (Named)
variable {d e y z h : Forest} {b : Book} {w : List Forest}

def Installed (b : Book) (d : Forest) (w : List Forest) :=
  Valid w ∧ demoteWord (depth d) b w = some d ∧ (w = [] ↔ d.cols.tail = [])

theorem joint_words (u : RealHead d) (v : RealHead e) (g : joint d e = some (y,z))
    (l : Interior y) (r : Interior z) :
    Installed (common d e) d (scanLetters y) ∧ Installed (common d e) e (scanLetters z) ∧
    (d < e ↔ scanLetters y < scanLetters z) := by
  obtain ⟨a,c,t,p,q,_⟩ := joint_run u.1 v.1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (t.symm.trans g))
  have x := p.local_iff.mpr l;have j := q.local_iff.mpr r
  have s := p.read u x;have b := q.read v j
  exact ⟨⟨s.1,s.2.2⟩,⟨b.1,b.2.2⟩,p.word_order q u v x j⟩

theorem high_word (u : RealHead d) (m : h ∈ (book d).high) (g : joint h d = some (y,z))
    (l : Interior y) (r : Interior z) : scanLetters y < scanLetters z :=
  (joint_words (R5ZTreeBT.book_real u.1 m) u g l r).2.2.mp (high_lt u.1 m)

def Calls (d : Forest) (w : List Forest) (h : Forest) :=
  h ∈ (book d).high ∨ ∃ e ∈ w, h ∈ Named.heads (tree e)

theorem drop (r : Raised b d y) (u : RealHead d) (l : Interior y) (t : Budget d y)
    (f : scanLetters y ≠ [d]) (k : Calls d (scanLetters y) h) : RealHead h ∧ weight h < weight d := by
  rcases k with m|⟨e,k,m⟩
  · exact ⟨R5ZTreeBT.book_real u.1 m,high_drop u.1 m⟩
  have v := (r.read u (r.local_iff.mpr l)).1
  exact ⟨(v.trees k).2 h m,upper_drop r u l t f k m⟩

theorem primary_run (u : RealHead d) (t : raiseHead d = some (primary d)) (k : best d = primary d) :
    ∃ w, encode d = some w ∧ Installed (book d) d w ∧ decode (depth d) (book d) w = some d ∧
      (w ≠ [d] → ∀ h, Calls d w h → RealHead h ∧ weight h < weight d) := by
  obtain ⟨y,g,r⟩ := raise u.1;rw [t] at g;obtain rfl := Option.some.inj g
  have l := local_iff.mpr (R5ZPaste.check_iff.mpr (R5ZBTFirst.primary_native u.1 k))
  have v := r.local_iff.mp l
  have w := encode_iff.mpr ⟨u,_,t,v,rfl⟩
  obtain ⟨a,_,j⟩ := r.read u l
  exact ⟨_,w,⟨a,j⟩,(decoded w).2.2,fun f _ m => drop r u v (primary_budget u.1.1) f m⟩

theorem blank_run (u : RealHead d) (a : (lifted d).2 = []) :
    ∃ w, encode d = some w ∧ Installed (book d) d w ∧ decode (depth d) (book d) w = some d ∧
      (w ≠ [d] → ∀ h, Calls d w h → RealHead h ∧ weight h < weight d) := by
  obtain ⟨y,t,r⟩ := raise u.1
  obtain ⟨e,k,_⟩ := r.blank a;rw [e] at t;exact primary_run u t k

theorem blank_order (u : RealHead d) (v : RealHead e) (a : (lifted d).2 = []) (c : (lifted e).2 = []) :
    ∃ w t, encode d = some w ∧ encode e = some t ∧ (d < e ↔ w < t) := by
  obtain ⟨y,z,g,r,s,_⟩ := joint_run u.1 v.1
  obtain ⟨y',p,r'⟩ := raise u.1;obtain ⟨z',q,s'⟩ := raise v.1
  obtain rfl := ((r.blank a).1.trans (r'.blank a).1.symm)
  obtain rfl := ((s.blank c).1.trans (s'.blank c).1.symm)
  have l := (r.blank a).2.2.1;have k := (s.blank c).2.2.1
  exact ⟨_,_,encode_iff.mpr ⟨u,_,p,l,rfl⟩,encode_iff.mpr ⟨v,_,q,k,rfl⟩,(joint_words u v g l k).2.2⟩

theorem read_iff (r : Raised b d y) (u : RealHead d) :
    Interior y ↔ Valid (scanLetters y) ∧ joinLetters (scanLetters y) = y :=
  r.local_iff.symm.trans (readable (r.strong u).1)

end R5ZRaisedBT

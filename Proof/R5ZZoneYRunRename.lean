import R5ZZoneYRunSupport
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZZoneYRun
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec
variable {p : Bool} {m n x : ℕ} {pre w u v t r : Word} {ds ys : Blocks}
variable {f : Word → Option Word} {a b : Form Word}

theorem zero_of_across {G : Word → Word → Prop} (h : Across G a b) (q : b = .zero) : a = .zero := by
  cases h <;> first | rfl | contradiction

theorem empty_term (h : Point v) : (words.read v).term = .zero ↔ v = [] := by
  constructor
  · intro e
    obtain ⟨x,rfl⟩ := h
    have q := term_parts (words.read (Y.raw x))
    rw [e] at q
    have z := List.map_eq_nil_iff.mp (show (pieces (words.read (Y.raw x))).map Sized.term = [] from q)
    have k := words_ok.fixed_read x
    apply k.symm.trans
    change (pieces (words.read (Y.raw x))).flatMap _ = []
    rw [z];rfl
  rintro rfl;rfl

def rename (f : Word → Option Word) (w : Word) : Option Word :=
  ((names w).mapM (words.rename f)).map (replace w)

theorem member_directory : u ∈ words.directory ds ↔ ∃ v ∈ ds, u ∈ leaves (words.read v).term := by
  rw [directory,Table.inside];simp

theorem rename_defined : (∃ t, rename f w = some t) ↔ ∀ v ∈ supportLeaves w, ∃ a, f v = some a := by
  have r : (∃ t, rename f w = some t) ↔ ∃ ys, (names w).mapM (words.rename f) = some ys := by
    unfold rename;cases (names w).mapM (words.rename f) <;> simp
  rw [r,Table.map_all]
  have z (v : Word) : (∃ y, words.rename f v = some y) ↔ ∀ a ∈ leaves (words.read v).term, ∃ b, f a = some b := by
    rw [← accepts];unfold Codec.rename;cases changeNames f (words.read v) <;> simp
  simp only [z,supportLeaves,member_directory]
  exact ⟨by rintro h a ⟨v,b,g⟩;exact h v b a g,fun h v b a g => h a ⟨v,b,g⟩⟩

def Used (w : Word) (f : Word → Option Word) (a b : Word) := a ∈ supportLeaves w ∧ f a = some b

theorem renamed_one (i : R5ZYZone.Internal w) (k : Increasing Y.score Y.score (Used w f))
    (m : v ∈ names w) (h : words.rename f v = some u) : Point u ∧ u ≠ [] ∧
    Across (Used w f) (words.read v).term (words.read u).term := by
  obtain ⟨t,b,rfl⟩ := Option.map_eq_some_iff.mp h
  have a : Across (Used w f) (words.read v).term t.term :=
    (Across.change b).refineGraph fun _ e _ z => ⟨member_directory.mpr ⟨_,m,e⟩,z⟩
  have n := native_names i v m
  have q := a.lawful k (word_ready.normal_all (native_names i) _ (List.mem_map_of_mem m))
  obtain ⟨x,e,_⟩ := words_ok.write t q
  have j : Point (words.write t) := ⟨x,e.symm⟩
  rw [words_ok.fixed_write q]
  exact ⟨j,fun z => positive i v m ((empty_term n).mp (zero_of_across a
    ((words_ok.fixed_write q).symm.trans ((empty_term j).mpr z)))),a⟩

theorem renamed (i : R5ZYZone.Internal w) (k : Increasing Y.score Y.score (Used w f))
    (h : rename f w = some t) :
    (names w).mapM (words.rename f) = some (names t) ∧ Native Y (names t) ∧
    atHead false t = refill (atHead false w) (names t) ∧ body (atHead false t) = body (atHead false w) ∧
    (∀ y, y ∈ supportLeaves t ↔ ∃ x, Used w f x y) ∧ replace t (names w) = w := by
  obtain ⟨ys,b,rfl⟩ := Option.map_eq_some_iff.mp h
  have j := Table.map_iff.mp b
  have g (y) (m : y ∈ ys) : Point y ∧ y ≠ [] := by
    obtain ⟨x,a,z⟩ := Table.memberRight j m
    obtain ⟨l,o,_⟩ := renamed_one i k a z
    exact ⟨l,o⟩
  have n : Native Y ys := fun _ m => (g _ m).1
  obtain ⟨e,d,c,r,z⟩ := ordinary i j.length_eq n (fun _ m => (g _ m).2)
  rw [c,r]
  refine ⟨b,n,e,d,?_,z⟩
  intro y;rw [member_directory]
  constructor
  · rintro ⟨v,m,l⟩
    obtain ⟨x,a,q⟩ := Table.memberRight j m
    obtain ⟨u,_,h⟩ := (renamed_one i k a q).2.2.reverse.each l
    exact ⟨_,h⟩
  rintro ⟨x,m,h⟩
  obtain ⟨v,u,d⟩ := member_directory.mp m
  obtain ⟨y',r,s⟩ := Table.memberLeft j u
  obtain ⟨v',a,_,b⟩ := (renamed_one i k u s).2.2.each d
  exact ⟨_,r,Option.some.inj (b.symm.trans h) ▸ a⟩

theorem lower_increasing (i : R5ZYZone.Internal w) :
    Increasing Y.score Y.score (Used w (words.low (supportLeaves w))) := by
  have q := (word_ready.valid (native_names i)).increasing
  constructor
  · rintro x y ⟨_,k⟩ _
    obtain ⟨j,_,rfl⟩ := Option.map_eq_some_iff.mp k
    rw [words_ok.tag,Small.epsilon]
  rintro x y u v ⟨_,a⟩ ⟨_,b⟩
  obtain ⟨j,f,rfl⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨k,g,rfl⟩ := Option.map_eq_some_iff.mp b
  rw [words_ok.tag,words_ok.tag];exact q.lt f g

def compress (w : Word) := rename (words.low (supportLeaves w)) w

theorem compressed (i : R5ZYZone.Internal w) : ∃ t, compress w = some t ∧
    words.replace (names w) = some (names t) ∧ Native Y (names t) ∧
    body (atHead false t) = body (atHead false w) ∧
    supportLeaves t = (List.range (supportLeaves w).length).map words.tag ∧
    rename (words.high (supportLeaves w)) t = some w := by
  have n := native_names i
  obtain ⟨ys,e⟩ := word_ready.replace_all n
  have k : compress w = some (replace w ys) := Option.map_eq_some_iff.mpr ⟨ys,e,rfl⟩
  obtain ⟨b,h,_,d,_,z⟩ := renamed i (lower_increasing i) k
  exact ⟨_,k,b,h,d,word_ready.exact_directory n b,
    Option.map_eq_some_iff.mpr ⟨_,word_ready.unreplace n b,z⟩⟩

end R5ZZoneYRun

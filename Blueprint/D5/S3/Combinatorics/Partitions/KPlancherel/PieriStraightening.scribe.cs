using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class PieriStraighteningDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGroups/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adjacent equal rows cancel by a transposition after isolating the asymmetric boundary roots. Iterating the transfer restores the earlier erasures and tracks the surviving endpoint.", H("PieriStraightening"), Blocks(
            Paragraph(Text("Adjacent equal rows cancel by a transposition after isolating the asymmetric boundary roots. Iterating the transfer restores the earlier erasures and tracks the surviving endpoint.")),
            Describe.Lean(DescribeId.Create("pieristraightening-finiterootproduct"),
                DeclarationHandle.Create(Module + ".finiteRootProduct"), H("finiteRootProduct"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def finiteRootProduct {R ι : Type*} [CommRing R] [DecidableEq ι] (E : Finset (ι × ι)) : AddMonoidAlgebra R (ι → ℤ)"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pieristraightening-evalfiniteroots"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots"), H("evalFiniteRoots"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def evalFiniteRoots {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (f : ℤ → R) (E : Finset (ι × ι)) (v : ι → ℤ) : R"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pieristraightening-evalfiniteroots-erase"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots_erase"), H("evalFiniteRoots_erase"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem evalFiniteRoots_erase {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (f : ℤ → R) {E : Finset (ι × ι)} {p : ι × ι} (hp : p ∈ E) (v : ι → ℤ) : evalFiniteRoots f E v = evalFiniteRoots f (E.erase p) v - evalFiniteRoots f (E.erase p) (v + (Pi.single p.1 1 - Pi.single p.2 1))"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pieristraightening-evalfiniteroots-twin"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots_twin"), H("evalFiniteRoots_twin"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem evalFiniteRoots_twin {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (f : ℤ → R) (E : Finset (ι × ι)) (a b : ι) (hab : a ≠ b) (hp : (a, b) ∈ E) (hs : let s := Equiv.swap a b (E.erase (a, b)).map (Equiv.prodCongr s s).toEmbedding = E.erase (a, b)) (v : ι → ℤ) : let x : ι → ℤ := Pi.single a 1 - Pi.single b 1 evalFiniteRoots f E (v ∘ Equiv.swap a b - x) = -evalFiniteRoots f E v"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pieristraightening-evalfiniteroots-twin-zero"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots_twin_zero"), H("evalFiniteRoots_twin_zero"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem evalFiniteRoots_twin_zero {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (f : ℤ → R) (E : Finset (ι × ι)) (a b : ι) (hab : a ≠ b) (hp : (a, b) ∈ E) (hs : let s := Equiv.swap a b (E.erase (a, b)).map (Equiv.prodCongr s s).toEmbedding = E.erase (a, b)) (v : ι → ℤ) (hv : v a + 1 = v b) : evalFiniteRoots f E v = 0"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pieristraightening-incrementedrowroots"),
                DeclarationHandle.Create(Module + ".incrementedRowRoots"), H("incrementedRowRoots"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def incrementedRowRoots (k : ℕ) (A : List ℕ) (b : Fin A.length) : Finset (Fin A.length × Fin A.length)"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pieristraightening-boundaryinto"),
                DeclarationHandle.Create(Module + ".boundaryInto"), H("boundaryInto"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def boundaryInto (k : ℕ) (A : List ℕ) (a : Fin A.length) : Finset (Fin A.length × Fin A.length)"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pieristraightening-integerrows"),
                DeclarationHandle.Create(Module + ".integerRows"), H("integerRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def integerRows (A : List ℕ) (a : Fin A.length) : ℤ"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pieristraightening-raisingboundary"),
                DeclarationHandle.Create(Module + ".raisingBoundary"), H("raisingBoundary"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def raisingBoundary (k : ℕ) (A : List ℕ) (b : Fin A.length) : ℕ"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pieristraightening-adjacentrowsuffix"),
                DeclarationHandle.Create(Module + ".AdjacentRowSuffix"), H("AdjacentRowSuffix"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("inductive AdjacentRowSuffix (k : ℕ) (A : List ℕ) : Fin A.length → Fin A.length → Prop | terminal (a b) (hab : b.val = a.val + 1) (heq : A.get a = A.get b) (h : A.length ≤ raisingBoundary k A b) : AdjacentRowSuffix k A a b | step (a b c d) (hab : b.val = a.val + 1) (heq : A.get a = A.get b) (hc : c.val = raisingBoundary k A b) (h : AdjacentRowSuffix k A c d) : AdjacentRowSuffix k A a b"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pieristraightening-evalfiniteroots-incremented-of-adjacentrowsuffix"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots_incremented_of_adjacentRowSuffix"), H("evalFiniteRoots_incremented_of_adjacentRowSuffix"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem evalFiniteRoots_incremented_of_adjacentRowSuffix {R : Type*} [CommRing R] (f : ℤ → R) {k : ℕ} {A : List ℕ} (hs : A.SortedGE) (hw : ∀ b : Fin A.length, A.get b < k) {a b : Fin A.length} (h : AdjacentRowSuffix k A a b) : let Y := fun c => evalFiniteRoots f (incrementedRowRoots k A c) (integerRows A + Pi.single c 1) (boundaryInto k A a = ∅ → Y b = 0) ∧ ∀ p ∈ boundaryInto k A a, Y b = Y p.1"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pieristraightening-raisingpolynomialrows-append-one-eq-incrementedrowroots"),
                DeclarationHandle.Create(Module + ".raisingPolynomialRows_append_one_eq_incrementedRowRoots"), H("raisingPolynomialRows_append_one_eq_incrementedRowRoots"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem raisingPolynomialRows_append_one_eq_incrementedRowRoots (k : ℕ) (A : List ℕ) : MvPolynomial.hsymm σ ℚ 1 * raisingPolynomialRows σ k A = raisingPolynomialRows σ k (A ++ [1]) + ∑ a ∈ incomingRows k A 0, evalFiniteRoots (completeAt σ) (incrementedRowRoots k A a) (integerRows A + Pi.single a 1)"))), DescribeRole.Theorem)), []));
}

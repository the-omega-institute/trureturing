using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class PieriRowsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGroups/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cancellation leaves exactly the incrementable rows for positive-width weak covers. Appending a length-one row supplies the zero-index column. The column-to-target map is injective before reduction.", H("PieriRows"), Blocks(
            Paragraph(Text("Cancellation leaves exactly the incrementable rows for positive-width weak covers. Appending a length-one row supplies the zero-index column. The column-to-target map is injective before reduction.")),
            Describe.Lean(DescribeId.Create("pierirows-weakrows"),
                DeclarationHandle.Create(Module + ".weakRows"), H("weakRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def weakRows (κ : YoungDiagram) (k : ℕ) (A : List ℕ) : Finset (Fin A.length)"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pierirows-sum-incrementedrows-eq-sum-weakrows"),
                DeclarationHandle.Create(Module + ".sum_incrementedRows_eq_sum_weakRows"), H("sum_incrementedRows_eq_sum_weakRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem sum_incrementedRows_eq_sum_weakRows {R : Type*} [CommRing R] (f : ℤ → R) (κ : YoungDiagram) (core : IsCore k κ) {A : List ℕ} (hs : A.SortedGE) (hsize : A.length = κ.colLen 0) (hget : ∀ a : Fin A.length, A.get a = shortHookCount κ k a.val) (hw : ∀ a : Fin A.length, A.get a < k) : let Y := fun a => evalFiniteRoots f (incrementedRowRoots k A a) (integerRows A + Pi.single a 1) ∑ a ∈ incomingRows k A 0, Y a = ∑ a ∈ weakRows κ k A, Y a"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-weakcovertargets"),
                DeclarationHandle.Create(Module + ".weakCoverTargets"), H("weakCoverTargets"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def weakCoverTargets (m : Multiplicities k) : Finset (Multiplicities k)"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pierirows-sourcepolynomial-oneboxpieri-iff-signedsum"),
                DeclarationHandle.Create(Module + ".sourcePolynomial_oneBoxPieri_iff_signedSum"), H("sourcePolynomial_oneBoxPieri_iff_signedSum"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem sourcePolynomial_oneBoxPieri_iff_signedSum (σ : Type*) [Fintype σ] [DecidableEq σ] (m : Multiplicities k) : MvPolynomial.hsymm σ ℚ 1 * sourcePolynomial σ m = ∑ n ∈ weakCoverTargets m, sourcePolynomial σ n ↔ raisingPolynomialRows σ k (rows m ++ [1]) + (∑ a ∈ incomingRows k (rows m) 0, evalFiniteRoots (completeAt σ) (incrementedRowRoots k (rows m) a) (integerRows (rows m) + Pi.single a 1)) = ∑ n ∈ weakCoverTargets m, sourcePolynomial σ n"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-rows-mem-pos-le"),
                DeclarationHandle.Create(Module + ".rows_mem_pos_le"), H("rows_mem_pos_le"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem rows_mem_pos_le {m : Multiplicities k} {p : ℕ} (hp : p ∈ rows m) : 0 < p ∧ p ≤ k"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-rows-liftreduced-get-lt"),
                DeclarationHandle.Create(Module + ".rows_liftReduced_get_lt"), H("rows_liftReduced_get_lt"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem rows_liftReduced_get_lt (r : Reduced k) (a : Fin (rows (liftReduced r)).length) : (rows (liftReduced r)).get a < k"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-rows-rawcolumntarget-zero"),
                DeclarationHandle.Create(Module + ".rows_rawColumnTarget_zero"), H("rows_rawColumnTarget_zero"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem rows_rawColumnTarget_zero (hk : 0 < k) (m : Multiplicities k) : rows (rawColumnTarget m ⟨0, hk⟩) = rows m ++ [1]"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-rows-rawcolumntarget-set"),
                DeclarationHandle.Create(Module + ".rows_rawColumnTarget_set"), H("rows_rawColumnTarget_set"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem rows_rawColumnTarget_set {m : Multiplicities k} (i : Fin k) (a : Fin (rows m).length) (hi : (rows m).get a = i.val) (hfirst : ∀ b : Fin (rows m).length, b < a → i.val < (rows m).get b) : rows (rawColumnTarget m i) = (rows m).set a.val (i.val + 1)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-raisingpolynomialrows-set-increase"),
                DeclarationHandle.Create(Module + ".raisingPolynomialRows_set_increase"), H("raisingPolynomialRows_set_increase"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem raisingPolynomialRows_set_increase (σ : Type*) [Fintype σ] [DecidableEq σ] (k : ℕ) (A : List ℕ) (a : Fin A.length) : raisingPolynomialRows σ k (A.set a.val (A.get a + 1)) = evalFiniteRoots (completeAt σ) (incrementedRowRoots k A a) (integerRows A + Pi.single a 1)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-pieri-of-polynomial"),
                DeclarationHandle.Create(Module + ".pieri_of_polynomial"), H("pieri_of_polynomial"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem pieri_of_polynomial {k : ℕ} (_hk : 0 < k) (m : Multiplicities k) (h : let σ := Fin (degree m + 1) MvPolynomial.hsymm σ ℚ 1 * sourcePolynomial σ m = ∑ n ∈ weakCoverTargets m, sourcePolynomial σ n) : ∑ i ∈ weakCoverColumns m, sourceCoefficient (rawColumnTarget m i) = sourceCoefficient m"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-mem-weakrows-iff"),
                DeclarationHandle.Create(Module + ".mem_weakRows_iff"), H("mem_weakRows_iff"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem mem_weakRows_iff (κ : YoungDiagram) (A : List ℕ) (hget : ∀ a : Fin A.length, A.get a = shortHookCount κ k a.val) (hw : ∀ a : Fin A.length, A.get a < k) (a : Fin A.length) : a ∈ weakRows κ k A ↔ Occupied κ (abacusHole κ a.val + 1) ∧ ¬ Occupied κ (abacusHole κ (a.val + k + 1 - shortHookCount κ k a.val) + 1)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-first-of-mem-weakrows"),
                DeclarationHandle.Create(Module + ".first_of_mem_weakRows"), H("first_of_mem_weakRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem first_of_mem_weakRows (κ : YoungDiagram) (core : IsCore k κ) {A : List ℕ} (hs : A.SortedGE) (hget : ∀ a : Fin A.length, A.get a = shortHookCount κ k a.val) (hw : ∀ a : Fin A.length, A.get a < k) {a : Fin A.length} (ha : a ∈ weakRows κ k A) (b : Fin A.length) (hb : b < a) : A.get a < A.get b"))), DescribeRole.Theorem)), []));
}

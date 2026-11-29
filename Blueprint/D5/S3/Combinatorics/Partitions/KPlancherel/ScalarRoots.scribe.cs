using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class ScalarRootsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Twin and shifted-mirror cancellation isolate the boundary-root terms. The reciprocal-factorial lowering identity expands the degree times a scalar value as a sum of fixed-root lowerings.", H("ScalarRoots"), Blocks(
            Paragraph(Text("Twin and shifted-mirror cancellation isolate the boundary-root terms. The reciprocal-factorial lowering identity expands the degree times a scalar value as a sum of fixed-root lowerings.")),
            Describe.Lean(DescribeId.Create("scalarroots-boundedweight"),
                DeclarationHandle.Create(Module + ".boundedWeight"), H("boundedWeight"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def boundedWeight {n : ℕ} (k : ℕ) (v : Fin n → ℤ) : Prop"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarroots-weightroots"),
                DeclarationHandle.Create(Module + ".weightRoots"), H("weightRoots"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def weightRoots {n : ℕ} (k : ℕ) (v : Fin n → ℤ) : Finset (Fin n × Fin n)"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarroots-weightvalue"),
                DeclarationHandle.Create(Module + ".weightValue"), H("weightValue"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def weightValue {n : ℕ} (k : ℕ) (v : Fin n → ℤ) : ℚ"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarroots-weightboundary"),
                DeclarationHandle.Create(Module + ".weightBoundary"), H("weightBoundary"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def weightBoundary {n : ℕ} (k : ℕ) (v : Fin n → ℤ) (a b : Fin n) : Finset (Fin n × Fin n)"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarroots-weightroots-twin-sdiff"),
                DeclarationHandle.Create(Module + ".weightRoots_twin_sdiff"), H("weightRoots_twin_sdiff"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem weightRoots_twin_sdiff {n : ℕ} (v : Fin n → ℤ) {a b : Fin n} (hab : b.val = a.val + 1) (hv : v a + 1 = v b) (hb : v b ≤ k) : RootTwin (weightRoots k v \\ weightBoundary k v a b) (a, b)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarroots-weightvalue-transfer-to-boundary"),
                DeclarationHandle.Create(Module + ".weightValue_transfer_to_boundary"), H("weightValue_transfer_to_boundary"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem weightValue_transfer_to_boundary {n : ℕ} (v : Fin n → ℤ) {a b c : Fin n} (hab : b.val = a.val + 1) (hv : v a + 1 = v b) (hb : v b ≤ k) (hS : weightBoundary k v a b = {(c, a)}) : evalFiniteRoots reciprocalFactorial (weightRoots k v) v = evalFiniteRoots reciprocalFactorial ((weightRoots k v).erase (c, a)) (v + (Pi.single c 1 - Pi.single b 1))"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarroots-mirrorcolumns"),
                DeclarationHandle.Create(Module + ".MirrorColumns"), H("MirrorColumns"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def MirrorColumns {n : ℕ} (cutoff : Fin n → ℤ) : List (Fin n × Fin n) → Prop | [] => False | [p] => ∀ i, i < p.1 → cutoff i ≠ p.2.val | p :: q :: qs => cutoff q.1 = p.1.val ∧ cutoff q.2 = p.2.val ∧ (∀ i, i < p.1 → cutoff i = p.2.val → i = q.2) ∧ MirrorColumns cutoff (q :: qs)"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarroots-weightvalue-zero-of-mirror-columns"),
                DeclarationHandle.Create(Module + ".weightValue_zero_of_mirror_columns"), H("weightValue_zero_of_mirror_columns"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem weightValue_zero_of_mirror_columns {n : ℕ} (v : Fin n → ℤ) (p : Fin n × Fin n) (ps : List (Fin n × Fin n)) (ho : (p :: ps).Pairwise (fun p q => q.2 < p.1)) (hadj : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1) (hdefect : v p.1 + 1 = v p.2) (hbound : v p.2 ≤ k) (hequal : ∀ q ∈ ps, v q.1 = v q.2) (hm : MirrorColumns (fun i => (i.val : ℤ) + k + 1 - v i) (p :: ps)) : weightValue k v = 0"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarroots-exitcolumns"),
                DeclarationHandle.Create(Module + ".ExitColumns"), H("ExitColumns"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def ExitColumns {n : ℕ} (cutoff : Fin n → ℤ) (r : Fin n) : List (Fin n × Fin n) → Prop | [] => False | [p] => r < p.1 ∧ cutoff r = p.2.val ∧ ∀ i, i.val + 1 = r.val → cutoff i < p.1.val | p :: q :: qs => cutoff q.1 = p.1.val ∧ cutoff q.2 = p.2.val ∧ ExitColumns cutoff r (q :: qs)"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarroots-cutoff-mirror-or-exit"),
                DeclarationHandle.Create(Module + ".cutoff_mirror_or_exit"), H("cutoff_mirror_or_exit"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem cutoff_mirror_or_exit {n : ℕ} (cutoff : Fin n → ℤ) (p : Fin n × Fin n) (hadj : p.2.val = p.1.val + 1) (hstrict : StrictMonoOn cutoff {i | i < p.1}) : ∃ ps : List (Fin n × Fin n), (p :: ps).Pairwise (fun p q => q.2 < p.1) ∧ (∀ q ∈ p :: ps, q.2.val = q.1.val + 1) ∧ (MirrorColumns cutoff (p :: ps) ∨ ∃ r, ExitColumns cutoff r (p :: ps))"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarroots-evalfiniteroots-powerset"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots_powerset"), H("evalFiniteRoots_powerset"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem evalFiniteRoots_powerset {R : Type*} [CommRing R] {n : ℕ} (f : ℤ → R) (E : Finset (Fin n × Fin n)) (v : Fin n → ℤ) : evalFiniteRoots f E v = ∑ U ∈ E.powerset, (-1 : R) ^ U.card * ∏ i, f (v i + (((U.filter fun p => p.1 = i).card : ℤ) - (U.filter fun p => p.2 = i).card))"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarroots-weightvalue-integerrows"),
                DeclarationHandle.Create(Module + ".weightValue_integerRows"), H("weightValue_integerRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem weightValue_integerRows (m : Multiplicities k) : weightValue k (integerRows (rows m)) = sourceCoefficient m"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarroots-evalfiniteroots-lower-sum"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots_lower_sum"), H("evalFiniteRoots_lower_sum"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem evalFiniteRoots_lower_sum {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n → ℤ) : ((∑ i, v i : ℤ) : ℚ) * evalFiniteRoots reciprocalFactorial E v = ∑ i, evalFiniteRoots reciprocalFactorial E (v - Pi.single i 1)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarroots-twin-eval-zero"),
                DeclarationHandle.Create(Module + ".eval_zero"), H("RootTwin.eval_zero"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem RootTwin.eval_zero {R : Type*} [CommRing R] {n : ℕ} {E : Finset (Fin n × Fin n)} {p : Fin n × Fin n} (h : RootTwin E p) (f : ℤ → R) (v : Fin n → ℤ) (hv : v p.1 + 1 = v p.2) : evalFiniteRoots f E v = 0"))), DescribeRole.Theorem)), []));
}

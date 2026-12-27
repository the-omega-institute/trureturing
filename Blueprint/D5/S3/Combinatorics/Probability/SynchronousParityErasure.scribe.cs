using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class SynchronousParityErasureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Synchronous parity erasure and overlapping readouts", H("Exact literal joint parity observation"), Blocks(
            Describe.Lean(DescribeId.Create("overlapping-missing-row-joint-eq"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SynchronousParityErasure.overlapping_missing_row_joint_eq"),
                H("Row-dependent missing bits preserve the entire overlapping readout"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary finite raw sample sets, if each raw row misses a block across every face using it, choose that block independently for the row. The involutive panel flip preserves every projected input label and hence every literal intersection token, while swapping the actual protected even and odd product weights. The complete joint output laws are identical."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("synchronous-missing-token-flip"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_missing_token_flip"),
                H("A token-dependent missing bit is a common-panel fibre involution"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a shared nonempty panel, a bit absent from all nonempty output faces can be flipped in all raw rows simultaneously. Nonempty face projections remain unchanged; empty faces remain empty because common flips preserve equality of any two projected labels."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("synchronous-nondiagnostic-joint-eq"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_nondiagnostic_joint_eq"),
                H("Nondiagnostic complete output masses agree exactly"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A complete token is nondiagnostic if the nonempty face outputs fail to cover all active blocks. Selecting a missing block and summing via the panel permutation equates its actual even and odd joint probability masses, including arbitrary overlapping faces."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diagnostic-row-identified"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SynchronousParityErasure.diagnostic_row_identified"),
                H("A covered diagnostic raw row is identified by the complete token"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the same complete literal token has a nonempty covering collection of faces touching a specified raw row, every panel in that fibre agrees on that entire row. No reconstruction of other raw rows is assumed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("synchronous-diagnostic-iff-constant"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_diagnostic_iff_constant"),
                H("Covering same-panel diagnosis is exactly a constant raw panel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the union of the synchronous face menu covers all blocks, nonempty faces cover all blocks exactly when every raw row equals the reference row. The equivalence holds at every positive panel horizon."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("synchronous-constant-token-mass"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_constant_token_mass"),
                H("Each covered constant-panel token has exactly one raw preimage"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The diagnostic row identification theorem applies to every row of a synchronous panel. Consequently the constant-panel token has a single raw tuple in its fibre, with actual mass the input word mass raised to the raw panel cardinality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("overlapping-covered-row-joint-ne"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SynchronousParityErasure.overlapping_covered_row_joint_ne"),
                H("Any fully covered raw row yields unequal parity laws"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary partially overlapping sample sets, the all-zero constant panel produces a token which identifies the specified covered row. The even law assigns it positive probability, whereas every odd panel within its fibre has zero product weight."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("overlapping-joint-eq-iff-missing-rows"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SynchronousParityErasure.overlapping_joint_eq_iff_missing_rows"),
                H("Exact arbitrary-overlap joint identifiability criterion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two protected parity laws induce equal complete joint observations if and only if every raw row misses a block across all channels using that row. The proof combines the actual row-wise flip fibre equality and the covered-row exclusive witness. It is not a claim of erasure equivalence under partial overlaps."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("synchronous-diagnostic-mass"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_diagnostic_mass"),
                H("Exact diagnostic reveal masses for both parities"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Summing the distinct constant-panel token masses on a covering synchronous menu yields (2 divided by the binary cube cardinality) raised to panel cardinality minus one in both parity laws. This consumes protected parity normalization and the exact raw fibre power."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("synchronous-joint-total-variation"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_joint_total_variation"),
                H("Exact total variation of the full joint output distribution"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On covering common panels, the constant-panel label map is injective; every token outside its image either is nondiagnostic with equal fibre masses or cannot occur. On the image each exclusive parity mass is the exact power. Summing the absolute differences over all dependent complete output tuples and dividing by two yields the diagnostic probability. Independent-group Blackwell equivalence, repeated minimax guessing, and overlap non-erasure counterexamples remain separate written mathematics."))), DescribeRole.Theorem))));
}

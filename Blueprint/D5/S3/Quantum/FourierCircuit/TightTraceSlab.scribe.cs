using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class TightTraceSlabDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Schur moment stability and the strict Bell trace cap",
        H("Schur moment stability and the strict Bell trace cap"), Blocks(
            Describe.Lean(DescribeId.Create("epsilon-bound"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/TightTraceSlab.epsilon_bound"),
                H("Bound the displacement between the extreme centered eigenvalues"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The spectral upper bound and the Schur norm inequality force the displacement below 57/10000."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("central-weight-bound"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/TightTraceSlab.central_weight_bound"),
                H("The Schur second moment limits the central weight"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Using the squared spectral bounds and central coordinate magnitude, the mass of the central coordinate is less than 24/10000."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("extreme-weight-bound"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/TightTraceSlab.extreme_weight_bound"),
                H("The Schur first moment supplies two large extreme weights"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A normalized three-point weight vector with the stated centroid and the small central weight has both extreme weights greater than 4935/10000."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("proper-pairing-bound"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/TightTraceSlab.proper_pairing_bound"),
                H("The opposed-extreme trace pairing strictly exceeds two"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("From the actual side-factor bounds and the square-root product of extreme weights, the matrix pairing is greater than two."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-matrix-test-impossible"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/TightTraceSlab.actual_matrix_test_impossible"),
                H("The three literal cross-matrix entries contradict the Bell test"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With opposite signs on the extreme matrix coordinates and the central coordinate unchanged, the assumed bound at two is impossible. Supply of this Bell test and the determinant orientation remains an explicit physical obligation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("spectral-lower-bound"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/TightTraceSlab.spectral_lower_bound"),
                H("Centered variance and the Schur norm force a large spectral radius"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The trace slab and the two norm bounds imply r>2/3."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("spectral-upper-bound"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/TightTraceSlab.spectral_upper_bound"),
                H("The radical cap forces an exact rational upper spectral window"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The displayed squared radical equality and upper cap imply r²<44709/100000."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-factor-bounds"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/TightTraceSlab.actual_factor_bounds"),
                H("Actual extreme and central square-root factors obey one-sided bounds"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Nonnegative factors with the displayed eigenvalue product squares give the needed two extreme comparisons and the central factor lower bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("slab-matrix-no-go"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/TightTraceSlab.slab_matrix_no_go"),
                H("The complete scalar Schur and matrix Bell slab is impossible"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Combine the exact radius window, displacement, centroid and second-moment bounds, with the three actual cross-matrix entry identities. The displayed premises include the frame-supplied norm and radical cap, and the signed Bell test. The physical Gram factorization and proof that these premises hold on the full tight-U tetrahedron slab are established in the accompanying mathematical argument rather than formalized here."))), DescribeRole.Theorem))));
}

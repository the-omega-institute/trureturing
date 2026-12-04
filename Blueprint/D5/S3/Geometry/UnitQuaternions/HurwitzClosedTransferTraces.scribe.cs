using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class HurwitzClosedTransferTracesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform native Hurwitz gates give exact endpoint and transported tangent traces at each positive length.",
        H("Closed-path traces of native Hurwitz transfers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("hurwitz-closed-transfer-traces"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/HurwitzClosedTransferTraces.closed_transfer_traces"),
                H("Endpoint return and conditional frame trace"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Choose the starting ray uniformly from the twelve projective Hurwitz rays. "
                        + "Each beat samples independently and uniformly from all sixty-four signed gate addresses. "
                        + "The scalar transfer P sums their endpoint weights. The tangent transfer K averages "
                        + "short-arc transport in the right frames, including the antipodal derivative at a negative lift.")),
                    Paragraph(Text("Multiplying the scaled cubic by a matrix power and taking its trace gives "
                        + "the two-step recurrence for positive powers. The two initial traces determine the solutions. "
                        + "At length n at least one, the scaled endpoint trace is sixteen to the n plus twice four "
                        + "to the n, and the scaled tangent trace is six times the same quantity.")),
                    Paragraph(Text("The diagonal of P to the n weights paths returning to their starting ray. "
                        + "The corresponding diagonal blocks of K to the n weight the traces of the ordered "
                        + "transport products along those same paths. Uniform averaging over starting rays divides "
                        + "both sums by twelve. The endpoint return probability is one plus two over four to the n, "
                        + "divided by twelve. The endpoint trace is strictly positive, and the quotient of the tangent "
                        + "and endpoint traces is six over two to the n. This is the probability-weighted mean trace "
                        + "conditional on return. Individual closed-path rotations retain their own traces and angles."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("hurwitz-scaled-eigenvalue-multiplicities"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/HurwitzClosedTransferTraces.scaled_transfer_multiplicities"),
                H("Multiplicities in the real diagonalizations"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Over the reals the two scaled symmetric matrices have orthonormal diagonalizations. "
                        + "The cubic forces every diagonal eigenvalue to equal zero, four, or sixteen. "
                        + "The trace and second trace determine the counts at four and sixteen, and the dimension "
                        + "determines the count at zero.")),
                    Paragraph(Text("In that eigenvalue order the endpoint counts are nine, two, and one. "
                        + "The tangent counts are eighteen, twelve, and six. The associated unscaled eigenvalues "
                        + "are zero, one quarter, and one for P, and zero, one eighth, and one half for K.")),
                    Paragraph(Text("The six infinitesimal rotation fields give concrete equality cases. For each axis a in {i,j,k}, "
                        + "take the left field a y and the right field y a at the canonical lift y. Their coordinates in direction b "
                        + "are the ordinary quaternionic dot products of y b with a y and with y a, respectively. Form a matrix F "
                        + "whose six columns contain these field values at the twelve rays in their three right-frame directions.")),
                    Paragraph(Text("In the native integral certificate, multiplying the 36 by 36 table for 32 K by F gives 16 F. "
                        + "Taking pairwise dot products of the columns in all 36 coordinates gives the Gram matrix 12 I. "
                        + "Thus each field is an eigenvector of K at one half, and the six columns are linearly independent. "
                        + "Since K is real symmetric and its multiplicity at one half is six, these fields span the entire eigenspace.")),
                    Paragraph(Text("The companion Lean application verifies the finite products in rotationField_eigen and rotationField_gram. "
                        + "It derives the span in slow_space_eq_rotation_span. In the unweighted Euclidean section norm, diagonalization gives "
                        + "the sharp bound ||K v|| ≤ ||v||/2, with equality on each rotation field. Every sampled leg transports tangent "
                        + "vectors isometrically. Averaging these transported vectors produces the contraction. The same application computes "
                        + "the characteristic polynomials, the real eigenspace dimensions, and the length-zero traces 12 and 36."))),
                DescribeRole.Theorem))));
}

using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class QutritByNPurityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp purity on two real Euclidean factors of dimensions 3 and n.",
        H("Real three-by-n purity"),
        Blocks(Describe.Lean(
            DescribeId.Create("sharp-normalized-purity"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/QutritByNPurity.sharp_normalized_purity"),
            H("The attained purity depends on n modulo four"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Take n > 0 and express the two real Euclidean factors in orthonormal coordinates. " +
                    "Fix the expectation on every real product vector to that of the identity " +
                    "divided by 3n. Every positive semidefinite matrix with these expectations " +
                    "has trace one. The maximum purity is (9n − δ)/(3n)^2, with δ equal to " +
                    "0, 6, 8 and 6 for residues 0, 1, 2 and 3 modulo four, respectively.")),
                Paragraph(Text(
                    "After rescaling by 3n, each oriented two-plane of the first factor selects " +
                    "a real skew contraction. The squared Frobenius deficits form a positive " +
                    "semidefinite quadratic form on real three-space. In odd order the defect " +
                    "is at least one on every unit direction. When n is two modulo four, the signed " +
                    "matching polynomial has at least one zero on the unit circle in every direction plane. " +
                    "Two orthogonal zero directions each lose at least two units.")),
                Paragraph(Text(
                    "Write n = 4q + r. Use q full quaternion multiplication blocks and one " +
                    "block with r right coordinates in the same coordinate convention. " +
                    "The raw traces of the squares of the residual blocks are 0, 3, 10 and 21. " +
                    "Their orthogonal sum with the full blocks gives one positive semidefinite " +
                    "state attaining the bound in each dimension."))),
            DescribeRole.Theorem))));
}

using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanDepthRemainderComparisonDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform depth comparison for mixed-rate resolvent remainders",
        H("Uniform depth comparison for mixed-rate resolvent remainders"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("relative-depth-remainder"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison.depthRemainder_compare"),
                H("Compare the remainders at two positive depths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For 0 < a ≤ b and s ≥ 0, the jth remainder decreases from a to b."
                    + " " + "Its value at a is at most (b/a)^(m+j) times its value at b."
                    + " " + "The positive remainder recursion separates the m factors that depend on depth from the two unit-rate factors."
                    + " " + "At each recursion step, the inverse-depth factor and the order of the tail account for the exponent."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("relative-depth-mass"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison.depthRemainderMass_compare"),
                H("Integrate the relative depth bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The half-line mass of the (j+1)st remainder satisfies the same relative bound with exponent m+j+1."
                    + " " + "Both positive-depth kernels are integrable on u > 0 and the common factor 4/π preserves the inequalities."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("remainder-depth-modulus"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison.depthRemainder_depth_lipschitz"),
                H("A uniform modulus on a ray bounded away from zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For fixed spectral input s ≥ 0 and depths at least lo > 0, the relative estimate bounds the difference by a constant times the depth difference."
                    + " " + "Factoring the difference of powers gives the explicit constant in terms of the lower endpoint remainder."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mass-depth-modulus"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison.depthRemainderMass_depth_lipschitz"),
                H("A uniform modulus for the integrated mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The same difference-of-powers argument applies to the integrated remainder."
                    + " " + "This modulus controls the change in the retained integral terms when the root comparison changes the depth."
                    + " " + "The constant applies to the entire ray above the positive lower endpoint."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth"))
        ]));
}

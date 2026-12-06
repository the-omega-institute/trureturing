using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class SphericalFourthDefectDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/SphericalFourthDefect.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fourth-moment correction on the real unit sphere",
        H("Fourth-moment correction on the real unit sphere"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spherical-fourth-defect-correction"),
                DeclarationHandle.Create(Owner + "fourth_moment_correction"),
                H("The axis and bisector determine the signed correction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let μ be a probability law on real d-tuples with squared coordinate sum one almost surely. " +
                        "Assume that each coordinate permutation and each single-coordinate sign flip preserves μ. " +
                        "Choose distinct coordinates i and j, which forces d ≥ 2. Set a = E[Xᵢ⁴], " +
                        "b = E[Xᵢ²Xⱼ²], and Δ = a − E[((Xᵢ + Xⱼ)/√2)⁴]. " +
                        "Then a − 3/[d(d + 2)] = 2(d − 1)Δ/(d + 2) and " +
                        "b − 1/[d(d + 2)] = −2Δ/(d + 2).")),
                    Paragraph(Text(
                        "Multiplying the sphere equation by Xᵢ² and taking expectations gives " +
                        "a + (d − 1)b = 1/d, since permutations equate the coordinate second moments " +
                        "and equate the mixed moments in the i-th row. Reflection in coordinate i equates " +
                        "the fourth moments of Xᵢ + Xⱼ and −Xᵢ + Xⱼ. Averaging their expansions cancels " +
                        "the odd terms and gives 2Δ = a − 3b after bisector normalization. " +
                        "Solving the two relations gives the stated corrections.")),
                    Paragraph(Text(
                        "For the uniform signed-axis law, a = 1/d, b = 0, and Δ = 1/(2d). " +
                        "For the uniform normalized-cube law, a = b = 1/d² and Δ = −1/d². " +
                        "The mixture with axis mass 2/(d + 2) has Δ = 0 and finite support. " +
                        "Coordinate permutations and central inversion alone permit the equal mixture " +
                        "of ±(1, 1)/√2 in dimension two. It gives a = b = 1/4 and Δ = −3/4, " +
                        "which violates the equations. The uniform law on ±(1, 0) preserves the " +
                        "individual sign flips and gives a = 1, b = 0, and Δ = 3/4 for i = 0, j = 1. " +
                        "It violates both equations when permutation symmetry is omitted.")),
                    Paragraph(Text(
                        "The remaining hypotheses are also needed. In dimension two the zero measure " +
                        "has unit-sphere support almost everywhere and both symmetries, but has mass zero. " +
                        "The unit point mass at the origin has both symmetries and violates the sphere condition. " +
                        "With distinct indices each gives a = b = Δ = 0, so the displayed corrections fail. " +
                        "If both indices select the first coordinate of the signed-axis law in dimension two, " +
                        "then a = b = 1/2 and Δ = −3/2. The equations fail at these values as well. " +
                        "These counterexamples follow by evaluating the moments of the specified measures."))),
                DescribeRole.Theorem))));
}

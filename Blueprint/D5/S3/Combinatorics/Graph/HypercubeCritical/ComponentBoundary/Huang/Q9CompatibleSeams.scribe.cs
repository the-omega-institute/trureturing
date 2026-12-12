using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang;

internal sealed class Q9CompatibleSeamsDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9CompatibleSeams";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Simultaneous mod-three seam compatibility in Q9",
        H("The boundary image and the entire affine fiber"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-compatible-seams-image"),
                DeclarationHandle.Create(Module + ".exists_boundary_iff"),
                H("Three compatibility equations describe the actual image"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Over ZMod 3, prescribe lower data Y of degree k and upper "
                    + "data Z of degree k+2. There exists a word F of degree k+1 with "
                    + "D F = Y and U F = Z exactly when D Y = 0, U Z = 0, and "
                    + "U Y + D Z = 0. The explicit right inverse on these "
                    + "compatible data is v1 Y + h0(Z - U(v1 Y)). The residual "
                    + "is closed under both boundaries; its h0 contraction has "
                    + "lower boundary zero and upper boundary equal to that residual. "
                    + "The indexing includes k=0 and empty ranks above nine, "
                    + "without identifying a negative degree with degree zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-compatible-seams-fiber"),
                DeclarationHandle.Create(Module + ".affine_fiber_iff"),
                H("Unique coordinates for every simultaneous quartet solution"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For compatible degree-three Y and degree-five Z, every "
                        + "rank-four solution is uniquely lift(Y,Z) + homogeneous(x). "
                        + "Here homogeneous is the existing 35-coordinate quartet "
                        + "chart U D v1 seed, and x is chart(F - lift(Y,Z)). Thus "
                        + "the coordinates describe the entire affine fiber and read the displacement's "
                        + "quartets containing axis 0 and omitting axis 1.")),
                    Paragraph(Text(
                        "Apply this parametrization to exact forced-vacancy filters "
                        + "in Q9: for each quartet q forced vacant, impose "
                        + "lift(Y,Z)(q) + homogeneous(x)(q) = 0. These are exact "
                        + "affine equations over ZMod 3. A requirement of a vacant "
                        + "facet in every quintet remains the disjunction over its "
                        + "five actual quartet facets; it does not prescribe one "
                        + "facet in advance. Integer boundary, ternary-lift, and "
                        + "remaining support requirements must still be checked "
                        + "for the original Q9 problem. Source registration: "
                        + "https://github.com/the-omega-institute/trureturing-requests/issues/1924#issuecomment-7643332580"))),
                DescribeRole.Theorem)),
        []));
}

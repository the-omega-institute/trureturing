using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.FiniteFields;

internal sealed class ProjectiveSidon17Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/FiniteFields/ProjectiveSidon17.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CharacterSums/nagyweiner2026extremalsecants");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The largest affine projective 2-Sidon sets over the field with seventeen elements have size six.",
        H("The affine projective 2-Sidon maximum over the field with seventeen elements"),
        Blocks(
            Describe.Lean(DescribeId.Create("projective-sidon-seventeen-definition"),
                DeclarationHandle.Create(Prefix + "IsProjectiveTwoSidon"),
                H("Projective 2-Sidon sets"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "A subset A of 𝔽₁₇ is projective 2-Sidon if, for every triple (a,b,c) with "
                    + "b² − ac ≠ 0, at most two two-element subsets {u,v} of A satisfy "
                    + "auv + b(u+v) + c = 0. Scaling the triple by a nonzero scalar multiplies "
                    + "the equation by that scalar and the discriminant by its square, so the "
                    + "condition depends only on the projective class."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("projective-sidon-seventeen-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The exact affine maximum is six"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The set {0,1,4,8,11,16} has six elements and is projective "
                        + "2-Sidon. Every affine projective 2-Sidon set in 𝔽₁₇ has at most six "
                        + "elements. This gives the affine maximum for q = 17 and h = 2 in "
                        + "Nagy and Weiner’s Problem 6.4.")),
                    Paragraph(Text("For the lower bound, scale every admissible triple to "
                        + "(0,1,c) or (1,b,c). The kernel checks the pair bound on the displayed "
                        + "set for all admissible triples in those two families.")),
                    Paragraph(Text("The property passes to subsets and is preserved by an "
                        + "affine map x ↦ r + dx with d ≠ 0. Substitution into the equation "
                        + "multiplies the discriminant by d², so any seven-element candidate "
                        + "can be normalized to contain 0 and 1.")),
                    Paragraph(Text("For each of the 3,003 normalized seven-element sets, the "
                        + "checker examines its six-element subsets for a partition into three "
                        + "pairs. The cross product of the first two rows (uv,u+v,1) proposes "
                        + "coefficients. The checker verifies the nonzero discriminant and three "
                        + "distinct solution pairs in the set. The kernel verifies success for "
                        + "every normalized set, which rules out all seven-element candidates.")),
                    Paragraph(Text("The general maximum distance separable (MDS) bound for an "
                        + "arc in the projective plane over an odd field of order q is q + 1. "
                        + "Here the extra condition bounds how many conic secants can pass "
                        + "through a point off the conic. The exact value six uses that condition.")),
                    Paragraph(Text("Cardinality six alone is insufficient. In {0,1,2,3,4,5}, "
                        + "the pairs {0,5}, {1,4}, and {2,3} all solve u + v = 5, whose "
                        + "coefficient triple (0,1,12) has discriminant 1."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("nagy-weiner-2026-projective-sidon-order-17"), ResolutionKind.Proved)))));
}

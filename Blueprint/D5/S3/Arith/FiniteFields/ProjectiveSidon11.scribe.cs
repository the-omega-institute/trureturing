using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.FiniteFields;

internal sealed class ProjectiveSidon11Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/FiniteFields/ProjectiveSidon11.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/nagyweiner2026extremalsecants");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The largest projective 2-Sidon sets over the field with eleven elements have size six.",
        H("The projective 2-Sidon maximum over the field with eleven elements"),
        Blocks(
            Describe.Lean(DescribeId.Create("projective-sidon-eleven-definition"),
                DeclarationHandle.Create(Prefix + "IsProjectiveTwoSidon"),
                H("Projective 2-Sidon sets"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "A subset A of the field 𝔽₁₁ is projective 2-Sidon if, for every triple (a,b,c) "
                    + "with b² − ac ≠ 0, at most two two-element subsets {u,v} of A satisfy "
                    + "auv + b(u+v) + c = 0. The equation is symmetric in u and v, and u ≠ v. "
                    + "Multiplication of the coefficients by a nonzero scalar multiplies the equation "
                    + "by that scalar and b² − ac by its square, so counting with triples is equivalent "
                    + "to counting with projective classes [a:b:c]."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("projective-sidon-eleven-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The exact maximum is six"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The set {0,1,2,3,4,6} has six elements and is projective 2-Sidon "
                        + "over 𝔽₁₁. Every projective 2-Sidon subset of 𝔽₁₁ has at most six elements. "
                        + "This determines the case q = 11, h = 2 of Nagy and Weiner's Problem 6.4 "
                        + "in arXiv:2610.28541v1. The problem for arbitrary q and h remains open.")),
                    Paragraph(Text("Each two-element subset has one representative with residues in "
                        + "increasing order. For the attaining set, test the eleven triples (0,1,c) "
                        + "and the 110 triples (1,b,c) with c ≠ b². Every admissible coefficient triple "
                        + "scales to one of these two charts.")),
                    Paragraph(Text("For the upper bound, the reflection u ↦ −c − u gives the pairs "
                        + "on the chart (0,1,c). The check examines all 330 seven-element subsets. "
                        + "In each subset some reflection has at least three pairs of distinct elements. "
                        + "Any larger set contains a seven-element subset and inherits its three pairs."))),
                DescribeRole.Theorem))));
}

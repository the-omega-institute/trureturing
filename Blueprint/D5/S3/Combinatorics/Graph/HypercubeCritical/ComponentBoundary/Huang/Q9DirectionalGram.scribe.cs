using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang;

internal sealed class Q9DirectionalGramDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9DirectionalGram";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Directional pairings in the ternary nine-cube",
        H("Axis exchanges from signed contraction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-directional-gram"),
                DeclarationHandle.Create(Module + ".directional_gram_pair"),
                H("Every direction pair recovers the cycle pairing"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Contraction and insertion are transposes for the coefficient "
                    + "pairing. For two lower-closed words over ZMod 3, lifting by "
                    + "the sum of the nine axes and contracting in any two directions "
                    + "gives the original pairing. This uses both signed "
                    + "anticommutation and the vanishing of nine in the field."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-support-exchange"),
                DeclarationHandle.Create(Module + ".support_exchange"),
                H("A nonzero residue norm forces quartet exchanges"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a lower-closed rank-three word of nonzero residue norm, "
                    + "a nonzero coefficient product in the directional Gram sum "
                    + "supplies a triple avoiding both directions. Both quartet "
                    + "extensions lie in the residue support. This constrains the "
                    + "single-seam reduction of Hong, Wu and Xia Problem 2. "
                    + "See Requests #1924, comment 7634154036."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-seam-constancy"),
                DeclarationHandle.Create(Module + ".seam_constancy"),
                H("One modular seam equation determines the other eight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The same coordinate homotopy gives a common signed seam "
                    + "pairing when the triple word is lower-closed and the "
                    + "quartet word is upper-closed modulo three."))),
                DescribeRole.Theorem)),
        []));
}

using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class CurvatureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"Prices are nonpositively curved\"", H("The paper, section \"Prices are nonpositively curved\""),
        Blocks(
            Paragraph(Text("The subsection \"Means\" is in Paper/Means.lean, Theorem thm:cn and its proof are in Paper/Fan.lean, the definition of CAT(0) spaces and Lemma lem:toolkit in Paper/Toolkit.lean; this file has Proposition prop:space.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Curvature.prop_space"),
                H("prop_space"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Proposition prop:space.** \"Every price on a set V is the pull-back of the metric of a price space.\" A price space is a complete CAT(0) space whose metric is a price.")))))));
}

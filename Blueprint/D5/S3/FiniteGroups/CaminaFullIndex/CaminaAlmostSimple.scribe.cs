using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.CaminaFullIndex;

internal sealed class CaminaAlmostSimpleDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/FiniteGroups/CaminaFullIndex/CaminaAlmostSimple";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The faithful action on the simple socle in the semilinear group.",
        H("The embedded simple socle"),
        Blocks(
            Describe.Lean(DescribeId.Create("camina-pslimage-normal"),
                DeclarationHandle.Create(Gid + ".pslImage_normal"),
                H("Normality of the PSL image"), StatementSource.FromAuthor(Disp(Seq(
                Word("Normal"), Open, Word("pslImage"), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("The embedded determinant-one projective classes form a normal subgroup of the semilinear group."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("camina-pslimage-simple"),
                DeclarationHandle.Create(Gid + ".pslImage_simple"),
                H("Simplicity of the PSL image"), StatementSource.FromAuthor(Disp(Seq(
                Word("IsSimpleGroup"), Open, Word("pslImage"), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("The embedding identifies this image with the simple degree-three projective special linear group."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("camina-pslimage-conj-injective"),
                DeclarationHandle.Create(Gid + ".pslImage_conj_injective"),
                H("Faithfulness on the PSL image"), StatementSource.FromAuthor(Disp(Seq(
                Word("Injective"), Open, Word("conjNormal"), Open, Word("pslImage"), Close, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("Conjugation of the semilinear group on the PSL image is injective."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("camina-almostsimplewithpsl"),
                DeclarationHandle.Create(Gid + ".almostSimpleWithPSL"),
                H("The sandwich between PSL and its automorphism group"), StatementSource.FromAuthor(Disp(Seq(
                Word("AlmostSimpleWithPSL")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("The injective ambient conjugation action restricts on the simple noncommutative PSL image to inner conjugation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("camina-pslimage-isleast-nontrivial-normal"),
                DeclarationHandle.Create(Gid + ".pslImage_isLeast_nontrivial_normal"),
                H("The socle"), StatementSource.FromAuthor(Disp(Seq(
                Word("IsLeast"), Open, OpenBrace, Word("S"), Colon, Word("Subgroup"), Word("Candidate"), Bar,
                Word("Normal"), Open, Word("S"), Close, Land, Word("S"), Neq, Seq(Perp),
                CloseBrace, Comma, Word("pslImage"), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("The PSL image is the least nontrivial normal subgroup. A nontrivial normal subgroup disjoint from it would centralize it, which contradicts faithfulness."))),
                DescribeRole.Theorem))));

    private static Formula Word(string name) => Seq(Operatorname, Grp(FormulaDsl.Id(name)));
}

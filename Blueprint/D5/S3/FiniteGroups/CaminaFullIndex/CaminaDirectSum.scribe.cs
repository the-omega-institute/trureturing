using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.CaminaFullIndex;

internal sealed class CaminaDirectSumDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/FiniteGroups/CaminaFullIndex/CaminaDirectSum";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An element of order three commuting with an invertible one-plus-two block.",
        H("A projective centralizer for a direct sum"),
        Blocks(
            Describe.Lean(DescribeId.Create("camina-onetwoblock"),
                DeclarationHandle.Create(Gid + ".oneTwoBlock"),
                H("One-plus-two block matrix"), StatementSource.FromAuthor(Disp(Seq(
                Forall, Word("a00"), Word("a11"), Word("a12"), Word("a21"), Word("a22"), Colon, Word("Field64"),
                Comma, Word("oneTwoBlock"), Open, Word("a00"), Comma, Word("a11"), Comma, Word("a12"),
                Comma, Word("a21"), Comma, Word("a22"), Close, Eq, Word("MatrixOfRows"), Open,
                Open, Word("a00"), Comma, D(0), Comma, D(0), Close, Comma,
                Open, D(0), Comma, Word("a11"), Comma, Word("a12"), Close, Comma,
                Open, D(0), Comma, Word("a21"), Comma, Word("a22"), Close, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("The first diagonal block is a00. The other diagonal block has successive rows a11 and a12, then a21 and a22. All entries outside these blocks are zero."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("camina-three-dvd-centralizer-of-one-two-block"),
                DeclarationHandle.Create(Gid + ".three_dvd_centralizer_of_one_two_block"),
                H("Centralizer of a direct sum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("For an invertible one-plus-two block, multiplication by a unit of order three on the line gives a commuting projective element of order three."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("camina-extension-projective-unit-card"),
                DeclarationHandle.Create(Gid + ".extension_projective_unit_card"),
                H("Order of the cubic unit quotient"), StatementSource.FromAuthor(Disp(Seq(
                Open, D(6, 4), Caret, D(3), Minus, D(1), Close, Slash,
                Open, D(6, 4), Minus, D(1), Close, Eq, D(4, 1, 6, 1), Land,
                D(3), Mid, D(4, 1, 6, 1)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("The quotient (64 cubed minus 1) divided by (64 minus 1) is 4161, which is divisible by 3."))),
                DescribeRole.Theorem))));

    private static Formula Word(string name) => Seq(Operatorname, Grp(FormulaDsl.Id(name)));
}

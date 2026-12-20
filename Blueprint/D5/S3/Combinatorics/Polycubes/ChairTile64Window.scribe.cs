using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ChairTile64WindowDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Extraction and deposit are inverse on the eight-bit window of a tile.",
        H("ChairTile64 Window Round Trips"),
        Blocks(
            Describe.Lean(DescribeId.Create("chair-window-extract-deposit"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Polycubes/ChairTile64Window.pext_pdep"),
                H("Extraction recovers a deposited byte"),
                StatementSource.FromAuthor(Disp(All(F.Id("b"), Call("BitVec", D(8)),
                    Equal(Call("pext", Call("pdep", F.Id("b"))), F.Id("b"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Deposit scatters the eight byte bits to positions 42, 43, 46, "
                    + "47, 58, 59, 62 and 63, in that order. Extraction gathers them in the same order. "
                    + "Each position has exactly one source bit."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("chair-window-deposit-extract"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Polycubes/ChairTile64Window.pdep_pext"),
                H("Deposit after extraction keeps the window"),
                StatementSource.FromAuthor(Disp(All(F.Id("w"), Call("BitVec", Seq(D(6), D(4))),
                    Equal(Call("pdep", Call("pext", F.Id("w"))),
                        Call("bitwiseAnd", F.Id("w"), F.Id("windowMask")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The mask windowMask is 0xCC00CC0000000000. Each set bit "
                    + "of that mask marks one of the eight positions. Deposit restores the input "
                    + "at those positions and clears all other bits."))), DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Equal(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, Seq(Open, variable, Sp, Colon, Sp, type, Close), Comma, Sp, body);
}

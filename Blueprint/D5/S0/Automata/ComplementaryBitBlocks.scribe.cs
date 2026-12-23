using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Automata;

internal sealed class ComplementaryBitBlocksDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Automata/ComplementaryBitBlocks";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Alternation and the join characterize absence of adjacent ones in complementary bit blocks.",
        H("Complementary Bit Blocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("no11-complementary-join"),
                DeclarationHandle.Create(Module + ".no11_complementary_append_iff"),
                H("Internal alternation and the boundary condition"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("No11", Call("concat", F.Id("q"), Call("complement", F.Id("q")))),
                    Sp, Iff, Sp, Call("Alternating", F.Id("q")), Sp, Land, Sp,
                    Call("No11AtJoin", F.Id("q"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The high block q and its bitwise complement have the same positive length. "
                    + "An adjacent pair internal to the high block cannot be 11. Its complement "
                    + "in the low block cannot be 11 either, so the original pair cannot be 00. "
                    + "The remaining pair joins the last high bit to the first low bit."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("no11-complementary-parity"),
                DeclarationHandle.Create(Module + ".no11_complementary_append_iff_parity"),
                H("Parity determines which alternating blocks pass the join"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("No11", Call("concat", F.Id("q"), Call("complement", F.Id("q")))),
                    Sp, Iff, Sp, Call("Alternating", F.Id("q")), Sp, Land, Sp,
                    Grp(Call("OddLength", F.Id("q")), Sp, Lor, Sp,
                        Call("EndsInZero", F.Id("q")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Odd block lengths admit either alternating phase. Even block lengths "
                    + "require that the high block end in zero. In length two, 10 followed by "
                    + "01 passes, while 01 followed by 10 has adjacent ones at the join. "
                    + "In section 38.25 of Quantum Geometry, length three gives 21 and 42. "
                    + "The additional ordering of the high and low block values selects 42. "
                    + "The statement concerns bit words and their order."))),
                DescribeRole.Theorem)),
        []));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}

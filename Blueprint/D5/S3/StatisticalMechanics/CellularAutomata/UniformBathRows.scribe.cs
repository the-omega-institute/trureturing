using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.CellularAutomata;

internal sealed class UniformBathRowsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/StatisticalMechanics/CellularAutomata/UniformBathRows.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The state of a reversible Boolean learner retains the outgoing row bits in a sixteen-chunk ring.",
        H("Fresh uniform bath and lookup-table rows"),
        Blocks(
            Paragraph(Text("The state consists of a three-bit stimulus, two three-bit spatial frames, "
                + "three four-bit gate tables and a forty-eight-bit ring. Each step advances the stimulus "
                + "by three modulo eight. Each axis selects a two-bit row in its gate table from the old "
                + "stimulus, in the orders (bit 0, bit 1), (bit 0, bit 2), (bit 1, bit 2), "
                + "with the first bit least significant. The law is a fixed family of three four-bit "
                + "tables. The incoming ring chunk occupies the lowest three bits and the outgoing "
                + "chunk is inserted at the highest three bits. BitAt denotes a one-bit row read. "
                + "Lane reads one bit of a three-bit word; Chunk reads three bits at offset three "
                + "times its index. The fields e, g and ring select the stimulus, gates and ring.")),
            Describe.Lean(DescribeId.Create("uniform-bath-reversible-step"),
                DeclarationHandle.Create(Owner + "reversible_step"),
                H("The complete update has a two-sided inverse"),
                StatementSource.FromAuthor(Disp(Reversible())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a selected row, the outgoing bit equals the incoming bit XOR "
                        + "the target bit XOR the old row. XOR that outgoing bit into the selected row. "
                        + "To reverse, first read the outgoing bit and recover the old gate; the recovered "
                        + "row and target determine the incoming bit. Undo the stimulus advance and restore "
                        + "the ring with the incoming chunk. The old current frame is archived as the new "
                        + "past frame, and the displacement is cancelled by recomputing the old prediction "
                        + "error. These operations reverse each other for every initial state and fixed law."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("uniform-bath-visited-row"),
                DeclarationHandle.Create(Owner + "uniformBath_row"),
                H("Uniform incoming chunks fix each visited row during the fresh horizon"),
                StatementSource.FromAuthor(Disp(RowLaw())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Visited means that the stimulus s.e, advanced by three modulo eight, "
                        + "selects row j on axis a in one of the first n steps. Run law s n iterates the "
                        + "update n times. All sixteen initial chunks equal the three-bit word b. "
                        + "During the first sixteen steps the incoming chunk still comes from the initial "
                        + "ring, so each selected row is set to its law bit XOR the corresponding bit of b. "
                        + "A row which has not yet been selected retains its initial value.")),
                    Paragraph(Text("Induct on the number of steps. At a fresh step, compare the selected "
                        + "row with j. If they agree the row-read law gives the required value directly. "
                        + "Otherwise the row is unchanged and the induction hypothesis gives the result. "
                        + "The bound includes n = 0 and n = 16. Further steps may read bits previously "
                        + "inserted at the high end of the ring, so the fresh-horizon premise is required."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("uniform-bath-total-gate-flips"),
                DeclarationHandle.Create(Owner + "uniformBath_total_gate_flips"),
                H("The sum of successive gate changes equals the endpoint Hamming distance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each selected row is written to the law bit XOR the corresponding uniform bath bit. "
                    + "A visit to an already selected row cannot change it again in the fresh horizon. "
                    + "Sum the one-row distances over the three four-row tables and the first n steps."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("uniform-bath-total-flips-complete-rows"),
                DeclarationHandle.Create(Owner + "uniformBath_total_gate_flips_of_all_rows"),
                H("With complete row coverage the total flips equal the initial distance to the bath-adjusted law"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When every row has been visited, the row law identifies every endpoint bit. "
                    + "Combining this with the previous theorem gives the Hamming distance to the adjusted target."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cold-ring-weight-equals-gate-flips"),
                DeclarationHandle.Create(Owner + "cold_ring_weight_eq_gate_flips"),
                H("A fresh initially empty ring stores one set bit per gate flip"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The outgoing chunk records exactly the three selected-row changes. "
                    + "During the first sixteen steps, every incoming chunk from an initially zero ring is zero. "
                    + "No earlier outgoing bit has reached the incoming position yet. The ring weight therefore "
                    + "accumulates exactly the successive Hamming distances."))),
                DescribeRole.Theorem))));

    private static Formula Op(string name, params Formula[] args) =>
        args.Length == 0 ? Seq(Operatorname, Grp(F.Id(name))) :
            new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Reversible()
    {
        Formula l = F.Id("l"), s = F.Id("s");
        return Seq(Forall, Sp, l, Colon, Sp, Op("Gates"), Comma, Sp,
            s, Colon, Sp, Op("State"), Comma, RowBreak, Grp(),
            Op("undo", l, Op("step", l, s)), Sp, Eq, Sp, s, Sp, Land, Sp,
            Op("step", l, Op("undo", l, s)), Sp, Eq, Sp, s);
    }

    private static Formula RowLaw()
    {
        Formula l = F.Id("l"), s = F.Id("s"), b = F.Id("b");
        Formula n = F.Id("n"), a = F.Id("a"), j = F.Id("j"), i = F.Id("i");
        Formula visited = Op("Visited", Op("e", s), n, a, j);
        Formula oldRow = Op("bitAt", Op("g", s, a), j);
        Formula lawRow = Op("bitAt", Seq(l, Open, a, Close), j);
        return Seq(Forall, Sp, l, Colon, Sp, Op("Gates"), Comma, Sp,
            s, Colon, Sp, Op("State"), Comma, Sp,
            b, Colon, Sp, Op("BitVec", D(3)), Comma, Sp,
            n, Colon, Sp, F.Id("Nat"), Comma, Sp,
            a, Colon, Sp, Op("Fin", D(3)), Comma, Sp,
            j, Colon, Sp, Op("BitVec", D(2)), Comma, RowBreak, Grp(),
            Open, Forall, Sp, i, Colon, Sp, Op("Fin", D(1, 6)), Comma, Sp,
            Op("chunk", Op("ring", s), Op("val", i)), Sp, Eq, Sp, b, Close,
            Sp, Land, Sp, n, Sp, Leq, Sp, D(1, 6), Sp, Rightarrow, RowBreak, Grp(),
            Op("bitAt", Op("g", Op("run", l, s, n), a), j), Sp, Eq, Sp,
            Open, F.Text, Grp(F.Id("if"), Sp), visited,
            F.Text, Grp(Sp, F.Id("then"), Sp), Op("xor", lawRow, Op("lane", b, a)),
            F.Text, Grp(Sp, F.Id("else"), Sp), oldRow, Close);
    }
}

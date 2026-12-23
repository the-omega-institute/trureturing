using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.CellularAutomata;

internal sealed class FixedCellReconstructionDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.";
    private static readonly Formula Phase = F.Id("r"), Field = F.Id("e");
    private static readonly Formula Rewrite = F.Id("d"), State = F.Id("s");
    private static readonly Formula Index = F.Id("I"), Mixer = F.Id("M");
    private static readonly Formula Frame = Op("BitVec", D(3)), Control = Op("BitVec", D(6));
    private static readonly Formula Cell = Op("Cell");
    private static readonly Formula Perm = Op("Perm", Control);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A second-order Boolean cell keeps its previous frame and updates its six-bit control by a permutation.",
        H("Reconstruction of coupled Boolean cells"),
        Blocks(
            Paragraph(Text("Cell is the triple consisting of the old three-bit frame, the current "
                + "three-bit frame and a six-bit control. The supplied phase r is a bijection of the "
                + "control words. The three adjacent two-bit codes of a control select the four "
                + "Boolean modes false, true, the first input and NAND. At axis k the inputs are "
                + "the old current-frame bits at axes k+1 and k+2 modulo three. The three-bit "
                + "external field e and six-bit rewrite d are kept as parameters. The forward "
                + "update archives the old current frame, XORs the old frame with the old-control "
                + "force and external field, and applies r after XORing the old control with d.")),
            Describe.Lean(DescribeId.Create("boolean-cell-reconstruction"),
                DeclarationHandle.Create(Owner + "cell_roundtrip"),
                H("Both cell inverse laws"),
                StatementSource.FromAuthor(Disp(CellLaw())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the inverse phase on the new control, then XOR with d. "
                    + "The archived old current frame and the reconstructed control determine the "
                    + "same force as in the forward step. XORing the force and field into the new "
                    + "current frame returns the old past frame. The argument works in both directions."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boolean-world-reconstruction"),
                DeclarationHandle.Create(Owner + "world_roundtrip"),
                H("A synchronous world reconstructs its field from archived frames"),
                StatementSource.FromAuthor(Disp(WorldLaw())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any site type I, the world is a function from I to Cell. "
                    + "The field mixer M maps the entire old current-frame function to a field at "
                    + "each site. The rewrite d is fixed as a function on sites. Every site archives "
                    + "its current frame during the synchronous update, so the inverse mixer uses "
                    + "exactly the original current-frame function. Apply the local two-sided inverse "
                    + "at each site and use extensional equality of worlds."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boolean-nested-cell-reconstruction"),
                DeclarationHandle.Create(Owner + "child_roundtrip"),
                H("A parent and its twice-updated child reconstruct each other"),
                StatementSource.FromAuthor(Disp(ChildLaw())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Here s is the parent-child pair. During a parent step the "
                    + "child takes two local steps with zero rewrite and field equal to the old parent "
                    + "current frame. The parent rewrite is the new child control XOR 42. Undo the "
                    + "parent with that retained child control. The archived old parent current "
                    + "determines the field for each of the child's two inverse steps. Reversing in "
                    + "this order recovers both complete cells. The parent field e is a fixed input "
                    + "in each direction."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boolean-cell-fixed-field-permission"),
                DeclarationHandle.Create(Owner + "permission_exact"),
                H("Exact fixed-field rewrite permission"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The old current frame becomes the new archive. With "
                    + "the first-step field fixed, the first public frame uses the already-mounted "
                    + "control. To install any prescribed next control, apply the inverse phase and "
                    + "XOR with the old control. This characterizes the whole set of successors."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boolean-cell-permission-counts"),
                DeclarationHandle.Create(Owner + "permission_counts"),
                H("Candidate and reachable successor counts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("There are 4096 cell states. Fixing only the archive leaves "
                    + "512 candidates, and the fixed field then leaves exactly the 64 reachable "
                    + "successors indexed by the new control. A static snapshot that fixes only "
                    + "the current frame has a different 512-state fiber."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boolean-world-independent-permission-counts"),
                DeclarationHandle.Create(Owner + "independent_permission_counts"),
                H("Independent commanded rewrites across a finite world"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a fixed starting world the mixer sees only the old "
                    + "current-frame function, so the field at each site is fixed as commands vary. "
                    + "A command specifies each site's rewrite independently. The product of the "
                    + "64-element local successor sets has cardinality 64 to the number of sites."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boolean-cell-next-target-fiber-card"),
                DeclarationHandle.Create(Owner + "nextTarget_fiber_card"),
                H("Exact multiplicities for second-step public targets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix the starting cell and both external fields. The first "
                    + "public frame is independent of the first-step rewrite, and that rewrite "
                    + "selects the next control bijectively. A second-step target fixes precisely "
                    + "the needed three-bit force after undoing the field and archived-current "
                    + "XORs. For each axis one constant mode matches the desired output bit. "
                    + "The projection and NAND modes each contribute when their output also "
                    + "matches. Multiply the three local counts because the control chunks are "
                    + "independent. Every target is reachable, with multiplicity depending on "
                    + "the mounted frame and target."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boolean-cell-compile-intent-spec"),
                DeclarationHandle.Create(Owner + "compileIntent_spec"),
                H("A minimum-Hamming command for any fixed-field two-step target"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Hold the initial cell, phase equivalence, and both external "
                    + "fields fixed. Enumerate all 64 commands and retain those that realize the "
                    + "specified second-step public frame when the second command is zero. The "
                    + "previous target-fiber formula gives a positive product for every target. "
                    + "A list minimum thus returns a feasible command. Its key is 64 times "
                    + "the population count plus the unsigned command code. The code lies in "
                    + "0 through 63, so the chosen command minimizes Hamming cost and chooses "
                    + "the smallest code among equal-cost feasible commands."))),
                DescribeRole.Theorem))));

    private static Formula Op(string name, params Formula[] args) =>
        args.Length == 0 ? Seq(Operatorname, Grp(F.Id(name))) :
            new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Par(Formula value) => Seq(Open, value, Close);

    private static Formula Pair(Formula a, Formula b) => Seq(a, Sp, Times, Sp, b);

    private static Formula Arrow(Formula a, Formula b) => Seq(a, Sp, To, Sp, b);

    private static Formula Both(string forward, string backward, Formula[] args)
    {
        Formula Step(string name, Formula s) => Op(name, [.. args, s]);
        return Seq(Step(backward, Step(forward, State)), Sp, Eq, Sp, State, Sp, Land, Sp,
            Step(forward, Step(backward, State)), Sp, Eq, Sp, State);
    }

    private static Formula CellLaw() => Seq(
        Forall, Sp, Phase, Colon, Sp, Par(Perm), Comma, Sp,
        Field, Colon, Sp, Frame, Comma, Sp, Rewrite, Colon, Sp, Control, Comma, Sp,
        State, Colon, Sp, Cell, Comma, RowBreak, Grp(),
        Both("cellStep", "cellUndo", [Phase, Field, Rewrite]));

    private static Formula WorldLaw() => Seq(
        Forall, Sp, Index, Colon, Sp, Op("Type"), Comma, Sp,
        Phase, Colon, Sp, Par(Perm), Comma, RowBreak, Grp(),
        Mixer, Colon, Sp, Arrow(Par(Arrow(Index, Frame)), Par(Arrow(Index, Frame))),
        Comma, Sp, Rewrite, Colon, Sp, Arrow(Index, Control), Comma, RowBreak, Grp(),
        State, Colon, Sp, Arrow(Index, Cell), Comma, RowBreak, Grp(),
        Both("worldStep", "worldUndo", [Phase, Mixer, Rewrite]));

    private static Formula ChildLaw() => Seq(
        Forall, Sp, Phase, Colon, Sp, Par(Perm), Comma, Sp,
        Field, Colon, Sp, Frame, Comma, Sp, State, Colon, Sp, Pair(Cell, Cell),
        Comma, RowBreak, Grp(), Both("childStep", "childUndo", [Phase, Field]));
}

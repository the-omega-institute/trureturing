using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer;

internal sealed class SongSmallDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSmall.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumRouting/song2026mixedtransfer");

    private static DocumentBlock Witness(string id, string name, string graph, byte order,
        Formula step, Formula period, byte shift) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(graph), StatementSource.FromAuthor(Disp(
                new Formula.Aligned([
                    Seq(Amp, F.Id("h"), Eq, D(order), Comma, Sp, F.Id("a"), Eq, step,
                        Comma, Sp, F.Id("T"), Eq, period, Comma, Sp, F.Id("g"), Eq, D(shift)),
                    Seq(Amp, F.Id("U"), Open, F.Id("t"), Close, F.Id("e"), Underscore, F.Id("x"),
                        Eq, GammaLower, Sp, F.Id("e"), Underscore, F.Id("y"), Sp, Iff, Sp,
                        GammaLower, Eq, D(1), Sp, Land, Sp, Exists, Sp, F.Id("k"), InMacro,
                        Mathbb, Grp(F.Id("Z")), Comma, Sp, F.Id("t"), Eq, F.Id("k"), F.Id("a"),
                        Sp, Land, Sp, F.Id("y"), Eq, F.Id("x"), Minus, F.Id("k"), F.Id("g")),
                    Seq(Amp, F.Id("U"), Open, Minus, F.Id("t"), Close, F.Id("e"), Underscore, F.Id("x"),
                        Eq, GammaLower, Sp, F.Id("e"), Underscore, F.Id("y"), Sp, Iff, Sp,
                        GammaLower, Eq, D(1), Sp, Land, Sp, Exists, Sp, F.Id("k"), InMacro,
                        Mathbb, Grp(F.Id("Z")), Comma, Sp, F.Id("t"), Eq, F.Id("k"), F.Id("a"),
                        Sp, Land, Sp, F.Id("y"), Eq, F.Id("x"), Plus, F.Id("k"), F.Id("g"))
                ]))), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text("The indicated graph is connected with inverse-disjoint steps. At vertex zero " +
                "the support of H has at least two distinct eigenvalues, T is the least positive Song return time, " +
                "and all residues t/T of transfers from zero form exactly (1/h)ℤ/ℤ. " +
                "The two column equivalences hold for every real t, all vertices x,y and all complex γ. " +
                "The displacement arithmetic is in the indicated cyclic group."))), DescribeRole.Theorem);

    private static Formula SqrtThreePeriod() => Seq(Frac, Grp(D(2), Pi), Grp(Sqrt, Grp(D(3))));

    private static DocumentBlock Description(string id, string name, string title, DescribeRole role,
        string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The directed six-cycle, four-cycle, triangle and an eight-vertex oriented Cayley graph realize the first four grids.",
        H("Exact cyclic witnesses for Song Question 4"),
        Blocks(
            Description("contract-triangle-steps", "triangleSteps", "Triangle connections",
                DescribeRole.Definition, "Use the singleton step set {1} in ℤ/3."),
            Description("contract-four-cycle-steps", "fourCycleSteps", "Four-cycle connections",
                DescribeRole.Definition, "Use the singleton step set {1} in ℤ/4."),
            Description("contract-six-cycle-steps", "sixCycleSteps", "Six-cycle connections",
                DescribeRole.Definition, "Use the singleton step set {1} in ℤ/6."),
            Description("contract-eight-vertex-steps", "eightVertexSteps", "Eight-vertex connections",
                DescribeRole.Definition, "Use the step set {1,2,5} in ℤ/8."),
            Description("contract-step3", "step3", "Triangle transfer spacing",
                DescribeRole.Definition, "The spacing is 2π/(3√3)."),
            Description("contract-step4", "step4", "Four-cycle transfer spacing",
                DescribeRole.Definition, "The spacing is π/2."),
            Description("contract-step6", "step6", "Six-cycle transfer spacing",
                DescribeRole.Definition, "The spacing is 2π/√3."),
            Description("contract-step8", "step8", "Eight-vertex transfer spacing",
                DescribeRole.Definition, "The spacing is π/4."),
            Description("contract-connections", "connections", "Steps as Cayley connections",
                DescribeRole.Definition, "For any natural n and finite step set S in ℤ/n, a multiplicatively written group element " +
                    "belongs to connections S exactly when its additive representative belongs to S."),
            Description("contract-cyclic-realization", "CyclicRealization", "Specifications of a cyclic witness",
                DescribeRole.Definition, "For n nonzero, step set S, order h, real spacing a and period T, and shift g in ℤ/n, the " +
                    "structure requires Realizes at zero with period T and grid h. For all real t, vertices x,y " +
                    "and complex γ, U(t)e_x = γe_y exactly when γ = 1 and an integer k satisfies t = ka and y = " +
                    "x−kg. For exp(itH), the same equivalence uses y = x+kg."),
            Paragraph(Text("For a connection set S on ℤ/n, A_xy = 1_S(y−x) − 1_S(x−y), " +
                "H = iA and U(t) = exp(−itH). Fourier modes diagonalize this actual signed walk. " +
                "A phase test in a suitable mode forces the transfer lattice, and checking every mode " +
                "at its generator proves the corresponding shift. The shift order gives the least return. " +
                "The zero mode and a nonzero frequency at vertex zero give nonstationarity.")),
            Witness("one-grid", "realizes_one", "Directed six-cycle on ℤ/6 with step {1}",
                1, SqrtThreePeriod(), SqrtThreePeriod(), 0),
            Witness("two-grid", "realizes_two", "Directed four-cycle on ℤ/4 with step {1}",
                2, Seq(Frac, Grp(Pi), Grp(D(2))), Pi, 2),
            Witness("three-grid", "realizes_three", "Directed triangle on ℤ/3 with step {1}",
                3, Seq(Frac, Grp(D(2), Pi), Grp(D(3), Sqrt, Grp(D(3)))), SqrtThreePeriod(), 1),
            Witness("four-grid", "realizes_four", "Cayley graph on ℤ/8 with steps {1,2,5}",
                4, Seq(Frac, Grp(Pi), Grp(D(4))), Pi, 2))));
}

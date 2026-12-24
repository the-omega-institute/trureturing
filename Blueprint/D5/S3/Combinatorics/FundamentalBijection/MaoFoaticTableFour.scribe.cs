using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FundamentalBijection;

internal sealed class MaoFoaticTableFourDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/mao2026foatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The five proposed telescoping identities hold at every positive size.",
        H("Five Foatic telescoping identities from Mao's Table 4"),
        Blocks(
            Paragraph(Text("For a permutation of the labels 1 through N, A and B indicate fixed points at 1 and N, K indicates that N maps to 1, and E indicates exactly one cycle. Cycles include fixed points as singletons. Lean represents N by n + 1 and each paper label by its Lean index plus one.")),
            Paragraph(Text("The Foata bijection F puts each cycle's maximum first, orders the cycles by increasing maxima, and reads the resulting word. The action for the ordered pair X–Y applies F, X, the inverse Foata map, and Y in that order. C complements values, R reverses positions, and I inverts. Q² applies reversal and complement, and D applies inversion followed by Q².")),
            Definition("rotation", "Rotation by 180 degrees",
                Equal(Apply(Rotation(), Pi), Apply(F.Id("C"), Apply(F.Id("R"), Pi))),
                "Reverse the positions and then complement the values."),
            Definition("antidiagonal", "Antidiagonal reflection",
                Equal(Apply(F.Id("D"), Pi), Apply(Rotation(), Inverse(Pi))),
                "Invert the permutation and then rotate it by 180 degrees."),
            Definition("foatic", "Foatic action",
                Equal(Apply(new Formula.Subscript(Tau, Seq(F.Id("X"), Minus, F.Id("Y"))), Pi),
                    Apply(F.Id("Y"), Apply(Inverse(F.Id("F")), Apply(F.Id("X"), Apply(F.Id("F"), Pi))))),
                "The actions X and Y are maps on permutations of the same size. Apply X to the Foata word and Y to the result of inverting the Foata bijection."),
            Definition("lastToFirst", "Last-to-first indicator",
                Equal(K(Pi), Indicator(Equal(Apply(Pi, F.Id("N")), D(1)))),
                "The indicator is the integer 1 if the last label maps to the first and 0 otherwise."),
            Definition("cycleCount", "Cycle count",
                Equal(CycleCount(Pi), new Formula.Absolute(Seq(
                    OpenBrace, D(1), Comma, Sp, Dot, Dot, Dot, Comma, Sp, F.Id("N"), CloseBrace,
                    Sp, Slash, Sp, new Formula.Subscript(Sim, Pi)))),
                "The quotient identifies two labels exactly when they lie in the same cycle of the permutation. Its cardinality is a natural number and includes the singleton classes of fixed points."),
            Definition("oneCycle", "One-cycle indicator",
                Equal(E(Pi), Indicator(Equal(CycleCount(Pi), D(1)))),
                "The indicator is the integer 1 if the cycle count is 1 and 0 otherwise."),
            Row("3", "Rotation–complement", "table4_row3", Rotation(), F.Id("C"), MinusBK,
                "Rotation of the Foata word exchanges the fixed endpoints under the inverse Foata map. The outgoing edge N to 1 is present exactly when the word contains adjacent N, 1 at sizes above one. The last canonical cycle starts at N and either continues with its image or is a terminal singleton. Reverse complementation preserves that ordered adjacent pair. At size one K is constant. The outer complement exchanges the last fixed-point indicator with K."),
            Row("4", "Rotation–reversal", "table4_row4", Rotation(), F.Id("R"), PlusAK,
                "Reverse complementation preserves the N to 1 indicator through Foata, and exchanges the fixed endpoints. The outer reversal exchanges the first fixed-point indicator with K."),
            Row("7", "Rotated inverse–inversion", "table4_row7", F.Id("D"), F.Id("I"), A,
                "Inversion preserves both fixed endpoints. Rotation of the inverted word exchanges them, and the Foata bijection preserves the two corresponding endpoint conditions."),
            Row("7", "Rotated inverse–inversion, alternate function", "table4_row7_alternate",
                F.Id("D"), F.Id("I"), p => Paren(MinusB(p)),
                "The same action exchanges both endpoint indicators, so the negative of the last indicator also gives the signed difference in the caption.", alternate: true),
            Row("8", "Complement–rotation", "table4_row8", F.Id("C"), Rotation(), MinusBE,
                "The Foata word starts with N exactly when there is one cycle. Complement exchanges the first-letter conditions for 1 and N. The outer rotation sends the first fixed-point condition to the last and preserves the cycle count by conjugation."),
            Row("9", "Reversal–rotation", "table4_row9", F.Id("R"), Rotation(), PlusAE,
                "Reversal interchanges starting and ending with N. Ending with N corresponds to fixing N, and starting with N corresponds to one cycle. The outer rotation sends the last fixed-point condition to the first and preserves the cycle count by conjugation."),
            Paragraph(Text("Summing each pointwise identity around an orbit cancels the two contributions from the telescoping function. The orbit average of the difference of fixed-point indicators is zero."))),
        []));

    private static DocumentBlock Definition(string declaration, string title, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create("mao-foata-table4-" + declaration.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static DocumentBlock Row(string number, string title, string declaration,
        Formula inner, Formula outer, Func<Formula, Formula> function, string proof,
        bool alternate = false) =>
        Describe.Lean(DescribeId.Create("mao-foata-table4-row" + number +
                (alternate ? "-alternate" : "")),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Identity(inner, outer, function)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(proof))),
            DescribeRole.Theorem, alternate ? null : new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("mao-2026-foatic-table4-row" + number),
                ResolutionKind.Proved,
                number == "7" ? [DeclarationHandle.Create(Prefix + "table4_row7_alternate")] : []));

    private static Formula Identity(Formula inner, Formula outer, Func<Formula, Formula> function)
    {
        var inverseFoata = Inverse(F.Id("F"));
        var composition = Paren(Seq(outer, Sp, Circ, Sp, inverseFoata, Sp, Circ, Sp,
            inner, Sp, Circ, Sp, F.Id("F")));
        var image = Seq(composition, Paren(Pi));
        var identity = new Formula.Relation(Subtract(A(Pi), B(Pi)),
            FormulaRelationOperator.Equal, Subtract(function(Pi), function(image)));
        return Disp(Seq(Forall, Sp, F.Id("N"), Sp, Ge, Sp, D(1), Comma, Sp, Forall, Sp,
            Pi, Sp, InMacro, Sp, new Formula.Subscript(F.Id("S"), F.Id("N")), Comma, Sp, identity));
    }

    private static Formula Paren(Formula body) => Seq(Open, body, Close);
    private static Formula Apply(Formula function, Formula argument) => new Formula.Apply(function, [argument]);
    private static Formula Equal(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Inverse(Formula function) => new Formula.Power(function, new Formula.Negate(D(1)));
    private static Formula Indicator(Formula condition) => Seq(OpenBracket, condition, CloseBracket);
    private static Formula CycleCount(Formula p) => Apply(Seq(Operatorname, Grp(F.Id("cyc"))), p);
    private static Formula Rotation() => new Formula.Power(F.Id("Q"), D(2));
    private static Formula A(Formula p) => new Formula.Apply(F.Id("A"), [p]);
    private static Formula B(Formula p) => new Formula.Apply(F.Id("B"), [p]);
    private static Formula K(Formula p) => new Formula.Apply(F.Id("K"), [p]);
    private static Formula E(Formula p) => new Formula.Apply(F.Id("E"), [p]);
    private static Formula MinusB(Formula p) => new Formula.Negate(B(p));
    private static Formula MinusBK(Formula p) => Paren(Subtract(MinusB(p), K(p)));
    private static Formula PlusAK(Formula p) => Paren(Add(A(p), K(p)));
    private static Formula MinusBE(Formula p) => Paren(Subtract(MinusB(p), E(p)));
    private static Formula PlusAE(Formula p) => Paren(Add(A(p), E(p)));
    private static Formula Add(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Subtract(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
}

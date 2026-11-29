using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.GRH.New.Columns;

internal sealed class UniformFourierClearingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/GRH/New/Columns/UniformFourierClearing.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single scalar clears all stage-zero Fourier powers at the level prime.",
        H("Uniform Fourier Clearing at the Level Prime"),
        Blocks(
            Paragraph(Text(
                "Fix admissible data D for parameters P, the prime N of D, and an embedding "
                + "I represented by PadicPlace N. Write E for its CM field, X for the stage-zero "
                + "index set, f for the number of infinite places, a for the column-weight bound, "
                + "and W for the complex Weyl coordinate space of weight kappa. A split model l "
                + "means IsSplitLevel D.nonInducedPlaces N, using this same embedding I. Put "
                + "d(S)=l.embedGL(diagN(D.InitIndex 0,S)), Dn=d(D.piPlaces), and "
                + "F=fourierOp(D.nonInducedRep 0). The lattice Lambda(t) is the existing "
                + "integralFormsAt D.Column t, and G(D,I,g,xi) is the existing stage-zero "
                + "weylGauge. These definitions retain the actual stage-zero weight, local "
                + "embedding, column space, conjugated translation and unnormalized Fourier sum.")),
            Describe.Lean(DescribeId.Create("uniform-diagonal-clearing"),
                DeclarationHandle.Create(Prefix + "weylGauge_pow_le_diagN"),
                H("A common scalar dominates every diagonal weight"),
                StatementSource.FromAuthor(DiagonalFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The formula quantifies over every finite set S of finite places, every "
                    + "adelic point g, and every coordinate vector xi in W. Stage zero has "
                    + "determinant exponent zero. After inversion, the extra diagonal acts with "
                    + "entry N to exponent e_i(S), the sum of the final-row tableau weights at "
                    + "the selected infinite places. Each exponent lies between zero and fa: "
                    + "the total tableau weight at each place is at most a. Since the N-adic "
                    + "absolute value of N is less than one, N^(fa) has absolute value at most "
                    + "N^e_i(S), coordinate by coordinate. The supremum norm gives the bound. "
                    + "This controls individual coordinates; it does not infer elementary "
                    + "divisors from a determinant-index estimate."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("uniform-fourier-powers"),
                DeclarationHandle.Create(Prefix + "pow_smul_fourierOp_pow_mem_integralFormsAt"),
                H("Every Fourier power has a uniform denominator"),
                StatementSource.FromAuthor(PowerFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For any integral column phi and any natural j, N^((j+1)fa) times "
                        + "F^j(phi) is integral at Dn. At j=0 the diagonal comparison with "
                        + "S=D.piPlaces cancels Dn. In each subsequent step the source's "
                        + "finite Fourier calculation sends Lambda(Dn) into "
                        + "Lambda(Dn*d(D.nonInducedPlaces)^(-1)). The Fourier coefficients "
                        + "have N-adic absolute value one, and the ultrametric inequality "
                        + "bounds the finite sum without dividing by its cardinality. The "
                        + "same diagonal comparison then costs one more N^(fa).")),
                    Paragraph(Text(
                        "The diagonal Schur formula, tableau-degree bounds, preservation of "
                        + "columns, and the Fourier reset calculation are reused from the "
                        + "compact GRH source through LiftCharacters. The uniform scalar "
                        + "estimate is a source-specific consequence. It establishes no full "
                        + "spanning assertion for projected Poincare images and no reduction "
                        + "in the complete proof's source size."))),
                DescribeRole.Theorem)),
        []));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Bound(string name, Formula type, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [new Formula.BoundVariable(FormulaIdentifier.Create(name), type)], body);
    private static Formula N => Call("N", F.Id("D"));
    private static Formula Fa => Seq(Call("f", F.Id("D")), Sp, Call("a", F.Id("D")));
    private static Formula Power(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));
    private static Formula Point(Formula s) => Call("d", F.Id("D"), F.Id("I"), F.Id("l"), s);
    private static Formula Gauge(Formula g, Formula x) => Call("G", F.Id("D"), F.Id("I"), g, x);
    private static Formula Lattice(Formula point) => Call("Lambda", F.Id("D"), F.Id("I"), F.Id("l"), point);
    private static Formula Common(Formula body) =>
        Bound("P", Call("Parameters"),
        Bound("D", Call("Data", F.Id("P")),
        Bound("I", Call("PadicPlace", N),
        Bound("l", Call("Split", F.Id("D"), F.Id("I")), body))));

    private static Formula DiagonalFormula() => Disp(Common(
        Bound("S", Call("Finset", Call("FinPlace", Call("E", F.Id("D")))),
        Bound("g", Call("Gf", Call("E", F.Id("D")), Call("X", F.Id("D"), D(0))),
        Bound("xi", Call("W", F.Id("D")),
            Seq(Gauge(F.Id("g"), Seq(Power(N, Fa), Cdot, Sp, F.Id("xi"))), Le, Sp,
                Gauge(Seq(F.Id("g"), Cdot, Sp, Power(Point(F.Id("S")), Seq(Minus, D(1)))), F.Id("xi")))))));

    private static Formula PowerFormula() => Disp(Common(
        Bound("j", Seq(Mathbb, Grp(F.Id("N"))),
        Bound("phi", Call("Stage", F.Id("D"), D(0)),
            Seq(F.Id("phi"), InMacro, Sp, Lattice(D(1)), Rightarrow, Sp,
                Power(N, Seq(Open, F.Id("j"), Plus, D(1), Close, Fa)), Cdot, Sp,
                Call("Apply", Power(Call("F", F.Id("D"), F.Id("I"), F.Id("l")), F.Id("j")), F.Id("phi")),
                InMacro, Sp, Lattice(Point(Call("piPlaces", F.Id("D")))))))));
}

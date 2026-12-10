using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Walks.VirenP8;

internal sealed class SupportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Walks/VirenP8/Support";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Observer/viren2026uniformaveragemixing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A positive probability law on at most sixteen distinct positive times gives uniform average mixing on the eight-vertex path.",
        H("Sixteen times suffice for uniform average mixing on the eight-vertex path"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("viren-p8-support"),
                DeclarationHandle.Create(Module + ".result"),
                H("A positive law with at most sixteen support times"),
                StatementSource.FromAuthor(F.Disp(SupportStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The vertices are numbered zero through seven, with an edge between consecutive vertices. "
                            + "The entries being averaged are the squared complex moduli of the exponential of time times the imaginary unit times the adjacency matrix. "
                            + "The law has a nonempty set of distinct positive real times and positive weights summing to one. "
                            + "Every entry of the averaged matrix equals one eighth.")),
                    Paragraph(Text(
                        "A diagonal change of phase relates the complex walk to the exponential of a real skew-symmetric path generator. "
                            + "Transposition and path reversal give sixteen off-diagonal representatives. "
                            + "The row sums then determine the diagonal. "
                            + "The sample matrix has these sixteen coordinates and a constant normalization row.")),
                    Paragraph(Text(
                        "The Appendix A times supply the columns of the exact sample matrix. "
                            + "Integer checks bound the error of a degree-twelve Taylor sum followed by eight rounded squarings. "
                            + "A preconditioned residual below one fortieth proves invertibility. "
                            + "The solution differs from the approximate weights by less than one two-hundred-fiftieth in the supremum norm, which proves positivity.")),
                    Paragraph(Text(
                        "Move the first sample through the interval from 0.77 to 2.14 and express the moving column in the original sample basis. "
                            + "The minimum of the continuous boundary functions is positive at one end and negative at the other. "
                            + "At a zero of this minimum, the moving column and the retained columns still give the same weighted coordinates, with one weight zero. "
                            + "Discard zero weights and sum the weights of indices with equal times. "
                            + "The minimum support size remains open."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("viren-2026-p8-fewer-than-seventeen-times"),
                    ResolutionKind.Proved)))));

    private static Formula SupportStatement()
    {
        var reals = F.Seq(F.Mathbb, F.Grp(F.Id("R")));
        var vertices = Call("Fin", Num(8));
        var support = Id("S");
        var time = Id("t");
        var row = Id("u");
        var column = Id("v");
        var weight = Call("w", time);
        var timeInSupport = F.Seq(time, F.Sp, F.InMacro, F.Sp, support);
        var positive = Quantify(F.Forall, timeInSupport,
            Conjoin(Lt(Num(0), time), Lt(Num(0), weight)));
        var normalized = Equal(OnSupport(timeInSupport, weight), Num(1));
        var transition = Call("exp", Multiply(Multiply(time, Id("i")), Id("A")));
        var probability = Call("normSq", new Formula.Apply(transition, [row, column]));
        var uniform = Equal(OnSupport(timeInSupport, Multiply(weight, probability)),
            F.Seq(F.Frac, F.Grp(Num(1)), F.Grp(Num(8))));
        return Quantify(F.Exists, Typed(support, Call("Finset", reals)),
            Quantify(F.Exists, Typed(Id("w"), F.Seq(reals, F.To, reals)),
                Conjoin(Call("Nonempty", support),
                    new Formula.Relation(Call("card", support), FormulaRelationOperator.LessThanOrEqual, Num(16)),
                    F.Seq(F.Open, positive, F.Close),
                    normalized,
                    Quantify(F.Forall, Typed(row, vertices),
                        Quantify(F.Forall, Typed(column, vertices), uniform)))));
    }

    private static Formula Typed(Formula name, Formula type) =>
        F.Seq(F.Open, name, F.Colon, F.Sp, type, F.Close);

    private static Formula Quantify(Formula quantifier, Formula binder, Formula body) =>
        F.Seq(quantifier, F.Sp, binder, F.Comma, F.Sp, F.Open, body, F.Close);

    private static Formula OnSupport(Formula binder, Formula term) =>
        F.Seq(new Formula.Subscript(F.Sum, binder), F.Sp, term);

    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);

    private static Formula Conjoin(params Formula[] clauses) =>
        F.Seq(clauses.SelectMany((clause, index) =>
            index == 0 ? new[] { clause } : new[] { F.Sp, F.Land, F.Sp, clause }).ToArray());
}

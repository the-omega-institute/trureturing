using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Convexity;

internal sealed class StieltjesDoublingRangeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Convexity/StieltjesDoublingRange.";

    private static readonly LibraryNoteRef Grabovsky =
        LibraryNoteRef.Create("D5/L/Convexity/grabovsky2022stieltjes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact set of pairs of values of a normalised finite Stieltjes mixture at a point and at a fixed multiple of it, with its equality case.",
        H("Two readings of a finite Stieltjes mixture"),
        Blocks(
            Paragraph(Text(
                "Let F(w) be a weighted mean of the functions 1/(1 + wt) with positions t at least 0. "
                + "Fix u > 0 and a factor Λ > 1. If F(u) is known, how much is known about F(Λu)? "
                + "The theorem gives the exact answer for finitely many atoms and says when the smallest value occurs.")),
            Define("stieltjes-mixture", "IsMixture", "Finite mixtures",
                Logic(Mixture, FormulaLogicOperator.Iff, MixtureBody()),
                "The weights are nonnegative and add up to 1, and the positions are nonnegative. The last condition says that some atom of positive weight has a positive position. "
                + "Atoms of weight zero and atoms at position zero are allowed. The sums run over the k atoms."),
            Define("stieltjes-mixture-reading", "reading", "The reading at w",
                Equal(Reading(X("w")), SumOver(new Formula.Fraction(P(X("i")), Seq(D(1), Plus, X("w"), Sp, T(X("i")))))),
                "This is F(w). At w = 0 it equals 1 for every mixture."),
            Describe.Lean(
                DescribeId.Create("doubling-reading-range"),
                DeclarationHandle.Create(Prefix + "doubling_reading_range"),
                H("The exact range of two readings"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Grabovsky),
                Blocks(
                    Paragraph(Text(
                        "The first clause says that the pairs (F(u), F(Λu)) are exactly the pairs (y, v) with 0 < y < 1 and y/(Λ - (Λ - 1)y) at most v and v < y. "
                        + "This set does not depend on u. The second clause says that two atoms with positive weights and positive positions already give every such pair. "
                        + "The third clause says that the lower end is reached exactly when all atoms of positive weight have the same position. "
                        + "The upper end v = y is never reached. For Λ = 4 and y = 1/2 the second reading ranges over the interval from 1/5, included, to 1/2, excluded.")),
                    Paragraph(Text(
                        "Proof. Put z = 1/(1 + ut) for an atom at t. Then z lies in the interval from 0, excluded, to 1, included, the weighted mean of z is y = F(u), and 1/(1 + Λut) = g(z) with g(z) = z/(Λ - (Λ - 1)z). "
                        + "The difference between g(z) and the tangent of g at y is Λ(Λ - 1)(z - y)²/((Λ - (Λ - 1)z)(Λ - (Λ - 1)y)²). "
                        + "Taking the weighted mean removes the linear term. So F(Λu) - g(y) is the weighted mean of these squares. "
                        + "It is nonnegative, and it is zero exactly when z = y for every atom of positive weight. "
                        + "The bounds F(Λu) < F(u) < 1 hold because 1/(1 + wt) strictly decreases in w for every t > 0.")),
                    Paragraph(Text(
                        "To reach a given pair, take weights 1 - y and y at z = y(1 - θ) and z = y + (1 - y)θ. The mean is y for every θ. "
                        + "The second reading depends continuously on θ in the interval from 0 to 1. It equals g(y) at θ = 0 and y at θ = 1. "
                        + "By the intermediate value theorem it equals v for some θ, and θ < 1 because v < y. Then both values z lie strictly between 0 and 1, so both positions t = (1/z - 1)/u are positive.")),
                    Paragraph(Text(
                        "The hypotheses are used. For u = 0 both readings are 1, and for Λ = 1 the two readings coincide. If all the weight sits at position 0, both readings are 1.")),
                    Paragraph(Text(
                        "This is an elementary two-point case in the setting of Nevanlinna-Pick interpolation for Stieltjes functions. "
                        + "Grabovsky recalls the general criterion for nodes in the open upper half-plane and describes the possible values at one further point. "
                        + "The parts read do not state the real normalised range above. No novelty is claimed."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Define(string id, string declaration, string title, Formula formula, string text) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title),
            StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))),
            DescribeRole.Definition);

    private static Formula X(string name) => F.Id(name);
    private static Formula Nat => Seq(Mathbb, Grp(X("N")));
    private static Formula Real => Seq(Mathbb, Grp(X("R")));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(X(name))), [.. args]);
    private static Formula P(Formula i) => new Formula.Apply(X("p"), [i]);
    private static Formula T(Formula i) => new Formula.Apply(X("t"), [i]);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) => new Formula.Logic(Par(a), op, Par(b));
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula AtMost(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Less(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula And(params Formula[] parts)
    {
        Formula result = parts[0];
        foreach (Formula part in parts[1..])
            result = Seq(result, Sp, Land, Sp, part);
        return result;
    }

    private static Formula Fin(Formula k) => Call("Fin", k);
    private static Formula Mixture => Call("IsMixture", X("p"), X("t"));
    private static Formula Reading(Formula w) => Call("reading", X("p"), X("t"), w);
    private static Formula Scaled => Seq(F.Lambda, Sp, X("u"));
    private static Formula SumOver(Formula body) =>
        Seq(new Formula.Subscript(Sum, Seq(X("i"), InMacro, Sp, Fin(X("k")))), Sp, body);
    private static Formula Lower(Formula y) =>
        new Formula.Fraction(y, Seq(F.Lambda, Minus, Par(Seq(F.Lambda, Minus, D(1))), Sp, y));

    private static Formula MixtureBody() => And(
        Par(All("i", Fin(X("k")), AtMost(D(0), P(X("i"))))),
        Equal(SumOver(P(X("i"))), D(1)),
        Par(All("i", Fin(X("k")), AtMost(D(0), T(X("i"))))),
        Less(D(0), SumOver(Seq(P(X("i")), Sp, T(X("i"))))));

    private static Formula Region() => And(
        Less(D(0), X("y")), Less(X("y"), D(1)), AtMost(Lower(X("y")), X("v")), Less(X("v"), X("y")));

    private static Formula Readings() => And(
        Equal(Reading(X("u")), X("y")), Equal(Reading(Scaled), X("v")));

    private static Formula Functions(Formula k) =>
        Seq(X("p"), Comma, X("t"), Colon, Sp, new Formula.TypeArrow(Fin(k), Real));

    private static Formula Statement() => new Formula.Aligned([
        Seq(Forall, Sp, F.Lambda, Comma, X("u"), InMacro, Sp, Real, Comma, Sp,
            Par(And(Less(D(1), F.Lambda), Less(D(0), X("u")))), Sp, Rightarrow),
        Seq(Open, Forall, Sp, X("y"), Comma, X("v"), InMacro, Sp, Real, Comma),
        Seq(Quad, Sp, Open, Exists, Sp, X("k"), InMacro, Sp, Nat, Comma, Sp, Exists, Sp, Functions(X("k")), Comma, Sp,
            And(Mixture, Readings()), Close),
        Seq(Quad, Sp, Leftrightarrow, Sp, Par(Region()), Close),
        Seq(Land, Sp, Open, Forall, Sp, X("y"), Comma, X("v"), InMacro, Sp, Real, Comma, Sp,
            Par(Region()), Sp, Rightarrow, Sp, Exists, Sp, Functions(D(2)), Comma),
        Seq(Quad, Sp, And(Mixture,
            Par(All("i", Fin(D(2)), And(Less(D(0), P(X("i"))), Less(D(0), T(X("i")))))), Readings()), Close),
        Seq(Land, Sp, Open, Forall, Sp, X("k"), InMacro, Sp, Nat, Comma, Sp, Forall, Sp, Functions(X("k")), Comma, Sp,
            Mixture, Sp, Rightarrow),
        Seq(Quad, Sp, Open, Equal(Reading(Scaled), Lower(Reading(X("u")))), Sp, Leftrightarrow),
        Seq(Quad, Quad, Sp, Forall, Sp, X("i"), Comma, X("j"), InMacro, Sp, Fin(X("k")), Comma, Sp,
            Par(And(Less(D(0), P(X("i"))), Less(D(0), P(X("j"))))), Sp, Rightarrow, Sp, Equal(T(X("i")), T(X("j"))), Close, Close),
    ]);
}

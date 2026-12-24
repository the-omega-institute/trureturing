using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Prediction;

internal sealed class IterateCoincidenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ObserverMemory/Prediction/IterateCoincidence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When two iterates agree on every self-map of a finite type, and how many iterate operations there are.",
        H("Iterates that agree on all self-maps"),
        Blocks(
            Paragraph(Text(
                "Let α be a finite type with |α| elements. For a self-map f of α, the iterate of order a "
                + "applies f exactly a times, and the iterate of order 0 is the identity. Write L for the least common "
                + "multiple of 1, 2, …, |α|, which is Nat.lcmUpto at |α| in Mathlib. All exponents are natural numbers.")),
            Describe.Lean(
                DescribeId.Create("iterate-coincidence-classification"),
                DeclarationHandle.Create(Prefix + "forall_iterate_eq_iff"),
                H("Which exponents agree on every self-map"),
                StatementSource.FromAuthor(Classification()),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/Semigroups/bulatov2017wordsseparation")),
                Blocks(
                    Paragraph(Text(
                        "The subtraction is truncated at 0. For the empty type and for one element the threshold is 0 "
                        + "and L = 1, so all exponents agree, as they must.")),
                    Paragraph(Text(
                        "Suppose first that both exponents are at least |α| − 1 and congruent modulo L. Every orbit enters a "
                        + "cycle of some length p after at most |α| − p steps. Then p is at most |α|, so p divides L, "
                        + "and the two iterates agree at every point.")),
                    Paragraph(Text(
                        "Conversely, let the iterates of two different orders a and b agree on every self-map. Number the "
                        + "elements 0, 1, …, |α| − 1. On the path that sends i to the smaller of i + 1 and |α| − 1, the "
                        + "point 0 is at the smaller of s and |α| − 1 after s steps, so both exponents are at least |α| − 1. "
                        + "For each l from 1 to |α| take the cycle of length l on 0, …, l − 1 and fix all other points. "
                        + "The point 0 is then at the remainder of s modulo l after s steps, so l divides the difference of "
                        + "the exponents. Hence L divides it.")),
                    Paragraph(Text(
                        "The threshold and the modulus come from different maps, which is why both are sharp at once. "
                        + "Bulatov, Karpova, Shur and Startsev state, without proof, the case a = |α| − 1, b = |α| − 1 + L "
                        + "as the shortest irreducible unary identity of the semigroup of all self-maps. The classification of all pairs "
                        + "is proved here directly."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("iterate-coincidence-count"),
                DeclarationHandle.Create(Prefix + "ncard_range_iterate"),
                H("The number of iterate operations"),
                StatementSource.FromAuthor(Count()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Each exponent a gives one operation, which sends every self-map f of α to its iterate of order a. "
                        + "Two exponents give the same operation exactly under the condition of the classification.")),
                    Paragraph(Text(
                        "The exponents below |α| − 1 are each alone in their class. An exponent at least |α| − 1 is "
                        + "equivalent to exactly one exponent among the L consecutive values starting at |α| − 1. The "
                        + "exponents smaller than (|α| − 1) + L therefore represent every operation exactly once."))),
                DescribeRole.Theorem))));

    private static Formula Size() => Seq(Lvert, Alpha, Rvert);

    private static Formula Lcm() => Seq(
        Operatorname, Grp(F.Id("lcm")), OpenBrace, F.Id("l"), InMacro, Mathbb, Grp(F.Id("N")), Mid, Sp,
        D(1), Le, Sp, F.Id("l"), Le, Sp, Size(), CloseBrace);

    private static Formula Power(Formula exponent) => Seq(F.Id("f"), Caret, Grp(exponent));

    private static Formula SelfMap() => Seq(F.Id("f"), Colon, Alpha, To, Sp, Alpha);

    private static Formula Classification()
    {
        var a = F.Id("a");
        var b = F.Id("b");
        var threshold = Seq(Size(), Minus, D(1));
        return Disp(new Formula.Aligned([
            Seq(Amp, Forall, Sp, a, Comma, b, InMacro, Mathbb, Grp(F.Id("N")), Comma, Quad, Sp,
                Open, Forall, Sp, SelfMap(), Comma, Sp, Power(a), Eq, Power(b), Close, Iff),
            Seq(Amp, a, Eq, b, Lor, Sp, Open, threshold, Le, Sp, a, Land, Sp, threshold, Le, Sp, b, Land, Sp,
                a, Equiv, Sp, b, Sp, Operatorname, Grp(F.Id("mod")), Sp, Lcm(), Close),
        ]));
    }

    private static Formula Count() => Disp(Seq(
        Lvert, OpenBrace, Open, SelfMap(), Close, Mapsto, Sp, Power(F.Id("a")), Mid, Sp,
        F.Id("a"), InMacro, Mathbb, Grp(F.Id("N")), CloseBrace, Rvert, Eq,
        Open, Size(), Minus, D(1), Close, Plus, Lcm()));
}

using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class NathansonProblem13FiniteSpectrumDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/nathanson2026sumintersections");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every finite set of positive integers containing one is a sum intersection spectrum over the nonnegative integers for every infinite index set.",
        H("Finite sum intersection spectra over the nonnegative integers"),
        Blocks(
            Describe.Lean(DescribeId.Create("nathanson-thirteen-result"),
                DeclarationHandle.Create("D5/S3/Arith/Additive/NathansonProblem13FiniteSpectrum.result"),
                H("Every finite positive spectrum containing one is realized"),
                StatementSource.FromAuthor(ResultFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Nathanson asks in arXiv:2604.04781v3, p. 13, “With respect to the additive abelian semigroup ℕ₀, is there a finite set X of positive integers with 1 ∈ X such that X ∉ H_Q(ℕ₀)?” The answer is no for every infinite Q. For each finite X ⊆ ℕ with 0 ∉ X and 1 ∈ X, the theorem constructs a family A with infinite range and spectrum X. The spectrum consists of the positive h with fold h (⋂ q, A q) = ⋂ q, fold h (A q). The fold uses tuples indexed by Fin h, giving exactly h summands with repetitions allowed.")),
                    Paragraph(Text("Choose an upper bound H for X. For each excluded d between 2 and H, put t = d(d + 1) and L = t + 1. Start with the common digit set {0, d} ∪ [L, 2L] and add d + 1 and t on the respective sides. The value t is a defect at order d and belongs to the common sumset from order d + 1 onward. Below t, divisibility by d forces common sums to use only 0 and d. Above t, the common interval and zero padding cover all possible sums.")),
                    Paragraph(Text("Successive radix packings combine the digit tests. Each base exceeds every low-coordinate sum of order at most H, so decoding preserves the componentwise intersection equalities at those orders. The least significant pair {0, 1} and {0, H + 1} preserves those equalities. For every h > H, the value H + 1 belongs to both h-fold sums by zero padding, while all h-fold sums from the common intersection are divisible by the least significant base.")),
                    Paragraph(Text("Keep the encoded pair and add infinitely many distinct supersets of its first member by adjoining distinct singletons outside that member. This preserves the common intersection and the intersections of all folded sets. An embedding of ℕ into Q gives a surjection from Q onto ℕ, which transfers the family and its infinite range to the prescribed index type."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("nathanson-2026-problem13-finite-spectrum"),
                    ResolutionKind.Proved))),
        []));

    private static Formula ResultFormula()
    {
        var x = F.Id("X");
        var indexType = F.Id("Q");
        var family = F.Id("A");
        var length = F.Id("h");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var setOfNaturals = Call(Named("Set"), naturals);

        var member = Call(family, F.Id("q"));
        var foldedIntersection = Call(Named("fold"), length, Par(Intersection(indexType, member)));
        var intersectionOfFolds = Intersection(indexType, Call(Named("fold"), length, Par(member)));
        var foldEquality = new Formula.Relation(foldedIntersection, FormulaRelationOperator.Equal, intersectionOfFolds);
        var positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, length);
        var spectrum = Seq(OpenBrace, length, Sp, Colon, Sp, naturals, Sp, Mid, Sp,
            new Formula.Logic(positive, FormulaLogicOperator.And, foldEquality), CloseBrace);

        var range = Call(Qualified("Set", "range"), family);
        var infiniteRange = Call(Qualified("Set", "Infinite"), Par(range));
        var exactSpectrum = new Formula.Relation(x, FormulaRelationOperator.Equal, spectrum);
        var zeroMember = new Formula.Relation(D(0), FormulaRelationOperator.MemberOf, x);
        var oneMember = new Formula.Relation(D(1), FormulaRelationOperator.MemberOf, x);
        return Disp(Seq(
            Forall, Sp, Binder("X", setOfNaturals), Sp,
            Binder("hX", Call(Qualified("Set", "Finite"), x)), Sp,
            Binder("hzero", new Formula.Not(Par(zeroMember))), Sp,
            Binder("hone", oneMember), Sp,
            Binder("Q", Seq(Named("Type"), Sp, F.Id("u"))), Sp,
            OpenBracket, Call(Named("Infinite"), indexType), CloseBracket, Comma, Sp,
            Exists, Sp, Binder("A", new Formula.TypeArrow(indexType, setOfNaturals)), Comma, Sp,
            new Formula.Logic(infiniteRange, FormulaLogicOperator.And, exactSpectrum)));
    }

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Qualified(string owner, string name) => Seq(Named(owner), Dot, Named(name));
    private static Formula Call(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Binder(string name, Formula type) => Par(Seq(F.Id(name), Sp, Colon, Sp, type));
    private static Formula Intersection(Formula indexType, Formula body) =>
        Call(Qualified("Set", "iInter"),
            Par(Seq(Named("fun"), Sp, Binder("q", indexType), Sp, Mapsto, Sp, body)));
}

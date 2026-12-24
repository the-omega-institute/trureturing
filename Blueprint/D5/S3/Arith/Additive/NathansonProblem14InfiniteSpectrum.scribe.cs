using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class NathansonProblem14InfiniteSpectrumDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/nathanson2026sumintersections");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every set of positive integers containing one is a sum intersection spectrum over the nonnegative integers for every infinite index set.",
        H("Infinite sum intersection spectra over the nonnegative integers"),
        Blocks(
            Describe.Lean(DescribeId.Create("nathanson-fourteen-result"),
                DeclarationHandle.Create("D5/S3/Arith/Additive/NathansonProblem14InfiniteSpectrum.result"),
                H("Every positive spectrum containing one is realized"),
                StatementSource.FromAuthor(ResultFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Nathanson asks in arXiv:2604.04781v3, p. 13, “With respect to the additive abelian semigroup ℕ₀, is there an infinite set X of positive integers with 1 ∈ X such that X ∉ H_Q(ℕ₀)?” The answer is no for every infinite Q. For each X ⊆ ℕ with 0 ∉ X and 1 ∈ X, the theorem constructs a family A with infinite range and spectrum X. Its positive h-fold sumsets use exactly h summands, with repetitions allowed, as on pp. 1–2.")),
                    Paragraph(Text("Start with B = E = {0}. At each stage the sets B and E are finite, their intersection C contains 0 and their common maximum M, and hE = hC for h ≥ K. Examine the orders d = 2, 3, …, leaving the pair fixed whenever d ∈ X. For an omitted d, choose L > (K + d)M and put w = d(d + 1)L. Adjoin the common intervals [dL, dL + M] and [w + 1, 2(w + 1)] to both sets. Adjoin (d + 1)L to B and w to E.")),
                    Paragraph(Text("Below w, a representation using a summand x in the first new interval can absorb any old E summand e. Replace x and e by x + e and 0 if x + e ≤ dL + M, or by x + e − M and M otherwise. Both replacements preserve the sum and the number of terms. A representation using only old E summands is a common sum at orders h ≥ K. At smaller orders its value is below L and any representation on either side uses only old elements.")),
                    Paragraph(Text("The value w is a new witness precisely at h = d. It is the sum of d copies of (d + 1)L on the B side and is available on the E side with zero padding. Common representations first attain it with d + 1 copies of dL. Above w the upper common interval and zero padding cover every possible sum. The new stability threshold is max(K, d + 1). Every old witness is bounded by KM, and all newly added common elements exceed KM.")),
                    Paragraph(Text("Take the increasing unions of B and E. A finite tuple of summands in a union already occurs at a finite stage, so equality at all stages gives equality in the limit. Each failure witness persists because subsequent common elements exceed it. Double both limiting sets to preserve all sumset equalities and leave every odd number outside the doubled pair. Retain the pair and adjoin a different odd singleton to each extra copy of the first set. These supersets preserve the intersections of the family and of its h-fold sumsets. A surjection from Q onto ℕ transfers the family and its infinite range to Q."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("nathanson-2026-problem14-infinite-spectrum"),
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

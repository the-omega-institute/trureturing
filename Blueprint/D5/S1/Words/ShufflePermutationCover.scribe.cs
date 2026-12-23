using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words;

internal sealed class ShufflePermutationCoverDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/ShufflePermutationCover.";
    private static readonly AssessedProvenance Source =
        AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Automata/grytczuk2024variations"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Eight letters suffice to refute the linear bound for shuffle permutation covers.",
        H("An Exponential Lower Bound for Shuffle Permutation Covers on Eight Letters"),
        Blocks(
            Entry("shuffle-permutation-similarity", "Splitting into similar subsequences", "Similar",
                SimilarFormula(), Source, DescribeRole.Definition,
                "The first position set and its complement each have cardinality n. Their increasing "
                    + "enumerations read both subwords in the original input order. The pointwise "
                    + "disjunction is exactly the paper's two orientations of γ-similarity, with "
                    + "the positional action γ(W) at i equal to W at γ(i). See Section 2.1, printed "
                    + "pages 3–4 of arXiv:2308.13882v2."),
            Entry("shuffle-permutation-conjecture", "Conjecture 3", "claim",
                ClaimFormula(), Source, DescribeRole.Definition,
                "Section 2.4, printed page 8 of arXiv:2308.13882v2, asserts that for every k there "
                    + "is a constant cₖ with mₖ(n) ≤ cₖ n for every n ≥ 1. The minimum-cover "
                    + "inequality becomes existence of a finite family X of at most Cn permutations "
                    + "covering all even words of length 2n. Evenness means each letter has even "
                    + "multiplicity. A real upper bound can be rounded up to a natural one. The "
                    + "length-four examples for m₂(2) in Proposition 2 confirm the half-length convention."),
            Entry("shuffle-permutation-refutation", "The eight-letter obstruction", "result",
                Disp(new Formula.Not(F.Id("claim"))), AssessedProvenance.FromRepo(), DescribeRole.Theorem,
                "Take the alphabet of size eight and write n = m + 3. There are 256 parity vectors "
                    + "for the letter counts of a half-word. Some class contains at least 8^m "
                    + "half-words. Concatenating two words in that class gives at least 64^m distinct "
                    + "even words. A covering permutation, a position subset, its ordered letters "
                    + "and a direction bit determine a covered word, giving at most 2|X|·32^n "
                    + "covered words. A cover of size at most Cn then forces "
                    + "2^m ≤ 65536 C(m + 3). The proof takes m = 2(65536 C + 4) and contradicts "
                    + "this inequality.",
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("grytczuk-pawlik-pleszczynski-shuffle-permutation-cover"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Entry(string id, string title, string declaration, Formula statement,
        AssessedProvenance provenance, DescribeRole role, string prose,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(statement), provenance, Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula SimilarFormula()
    {
        var k = F.Id("k");
        var n = F.Id("n");
        var w = F.Id("w");
        var g = F.Id("g");
        var s = F.Id("s");
        var i = F.Id("i");
        var complement = Call("compl", s);
        Formula Read(Formula set, string sizeProof, Formula index) =>
            new Formula.Apply(w, [Call("orderEmbOfFin", set, F.Id(sizeProof), index)]);
        var permuted = new Formula.Apply(g, [i]);
        var forward = All("i", Call("Fin", n),
            Rel(Read(s, "hs", i), FormulaRelationOperator.Equal, Read(complement, "ht", permuted)));
        var reverse = All("i", Call("Fin", n),
            Rel(Read(complement, "ht", i), FormulaRelationOperator.Equal, Read(s, "hs", permuted)));
        var split = ExistsF("s", Call("Finset", Positions(n)),
            ExistsF("hs", Par(Rel(Call("card", s), FormulaRelationOperator.Equal, n)),
                ExistsF("ht", Par(Rel(Call("card", complement), FormulaRelationOperator.Equal, n)),
                    Par(Logic(Par(forward), FormulaLogicOperator.Or, Par(reverse))))));
        return Disp(All("k", F.Id("Nat"), All("n", F.Id("Nat"),
            All("w", WordType(k, n), All("g", PermType(n),
                Logic(Call("Similar", w, g), FormulaLogicOperator.Iff, Par(split)))))));
    }

    private static Formula ClaimFormula()
    {
        var k = F.Id("k");
        var n = F.Id("n");
        var c = F.Id("C");
        var x = F.Id("X");
        var w = F.Id("w");
        var g = F.Id("g");
        var a = F.Id("a");
        var counts = All("a", Call("Fin", k), Call("Even", Call("count", Call("ofFn", w), a)));
        var witness = ExistsF("g", PermType(n),
            Logic(Rel(g, FormulaRelationOperator.MemberOf, x), FormulaLogicOperator.And, Call("Similar", w, g)));
        var covered = All("w", WordType(k, n),
            Logic(Par(counts), FormulaLogicOperator.Implies, Par(witness)));
        var size = Rel(Call("card", x), FormulaRelationOperator.LessThanOrEqual, Seq(c, Sp, Cdot, Sp, n));
        var cover = ExistsF("X", Call("Finset", PermType(n)),
            Logic(size, FormulaLogicOperator.And, Par(covered)));
        var claim = All("k", F.Id("Nat"), ExistsF("C", F.Id("Nat"), All("n", F.Id("Nat"),
            Logic(Rel(D(0), FormulaRelationOperator.LessThan, n), FormulaLogicOperator.Implies, Par(cover)))));
        return Disp(Logic(F.Id("claim"), FormulaLogicOperator.Iff, Par(claim)));
    }

    private static Formula Positions(Formula n) => Call("Fin", Seq(n, Sp, Plus, Sp, n));

    private static Formula WordType(Formula k, Formula n) => Par(Seq(Positions(n), Sp, To, Sp, Call("Fin", k)));

    private static Formula PermType(Formula n) => Call("Perm", Call("Fin", n));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Par(Formula value) => Seq(Left, Open, value, Right, Close);

    private static Formula Rel(Formula left, FormulaRelationOperator op, Formula right) =>
        new Formula.Relation(left, op, right);

    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(left, op, right);

    private static Formula All(string variable, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(variable), domain, body);

    private static Formula ExistsF(string variable, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(variable), domain, body);
}

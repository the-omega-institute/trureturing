using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.SaganSundaramEL;

internal sealed class SaganAllIntervalsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/SaganSundaramEL/AllIntervals";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/sagansundaram2026orderedsetpartitions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Divisible ordered partitions admit strict and weak EL-labelings on every closed interval.",
        H("Sagan–Sundaram's EL-labeling question"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sagan-sundaram-divisible-merge-labels"),
                DeclarationHandle.Create(Module + ".coverLabel_merge"),
                H("The two merge labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Write n = dm, N = n choose two and k for the number of blocks of the source. Call a cut bad if some value in the left block exceeds some value in the right block. The strict label is m−k+b at a bad cut and N−g at a good cut. Here b and g count cuts of the corresponding kind strictly to its right among all present cuts. The weak label subtracts m−k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sagan-sundaram-question-two-eight"),
                DeclarationHandle.Create(Module + ".sagan_sundaram_question_2_8"),
                H("EL-labelings of the divisible ordered-partition poset"),
                StatementSource.FromAuthor(Disp(Settlement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Question 2.8 in Sagan and Sundaram, arXiv:2506.23355v3, §2, asks for an EL-labeling of the ordered d-divisible partition poset. The construction works for all natural d and m on Fin (dm) with the adjoined bottom. When dm = 0 the poset is a singleton.")),
                    Paragraph(Text("The two functions label actual cover edges globally by integers from zero through (dm) choose two. Both assign the count of cross-block inversions to a bottom edge. Above bottom they assign the strict and weak merge formulas in the preceding declaration.")),
                    Paragraph(Text("Faces and Nonbottom denote the face and nonbottom carriers. Labels is the type of maps from actual covers to Fin ((dm) choose two plus one). The cover arguments h package the corresponding edges. MaxChains denotes chains maximal by inclusion in the specified interval. Strict and Weak test adjacent labels and Lex compares the two ascending words using strict order on natural labels.")),
                    Paragraph(Text("In every closed interval there is a single maximal chain that is uniquely strictly rising for the strict labeling and uniquely weakly rising for the weak labeling. Under each labeling its word is strictly lexicographically smaller than the word of every other maximal chain. Words follow the unique ascending cover paths, and an interval with equal endpoints has the empty word.")),
                    Paragraph(Text("Above bottom, transfer the native greedy proof to the exact divisible restriction. From bottom, choose the blockwise sorted atom followed by its rising suffix. It has the unique least bottom label. Every other atom has a feasible bad merge, so a rising suffix would start with a label strictly below its bottom-edge label."))),
                DescribeRole.Theorem))));

    internal static Formula Settlement()
    {
        var d = F.Id("d");
        var m = F.Id("m");
        var s = F.Id("s");
        var w = F.Id("w");
        var a = F.Id("a");
        var b = F.Id("b");
        var h = F.Id("h");
        var x = F.Id("x");
        var y = F.Id("y");
        var c = F.Id("c");
        var t = F.Id("t");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var faces = Call("Faces", d, m);
        var parts = Call("Nonbottom", d, m);
        var chains = Call("MaxChains", x, y);
        var labels = Call("Labels", d, m);
        var bottomEdge = Call("BottomEdge", a, h);
        var mergeEdge = Call("MergeEdge", a, b, h);
        var bottom = All("a", parts, All("h", Call("BottomCover", a),
            Both(Equal(Call("Val", s, bottomEdge), Call("Inv", a)),
                Equal(Call("Val", w, bottomEdge), Call("Inv", a)))));
        var merges = All("a", parts, All("b", parts, All("h", Call("Cover", a, b),
            Both(Equal(Call("Val", s, mergeEdge), Call("StrictLabel", m, a, b)),
                Equal(Call("Val", w, mergeEdge), Call("WeakLabel", m, a, b))))));
        var uniqueStrict = All("t", chains, Iff(Call("Strict", s, t), Equal(t, c)));
        var uniqueWeak = All("t", chains, Iff(Call("Weak", w, t), Equal(t, c)));
        var lex = All("t", chains, If(NotEqual(t, c),
            Both(Call("Lex", s, c, t), Call("Lex", w, c, t))));
        var intervals = All("x", faces, All("y", faces,
            If(new Formula.Relation(x, FormulaRelationOperator.LessThanOrEqual, y),
                Some("c", chains, Both(uniqueStrict, Both(uniqueWeak, lex))))));
        return All("d", nat, All("m", nat,
            Some("s", labels, Some("w", labels, Both(bottom, Both(merges, intervals))))));
    }

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Some(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, Seq(Open, right, Close));
    private static Formula Both(Formula left, Formula right) =>
        new Formula.Logic(Seq(Open, left, Close), FormulaLogicOperator.And, Seq(Open, right, Close));
}

using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Games;

internal sealed class MakiLeastSubtractionRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Games/MakiLeastSubtractionRefutation";
    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/Computability/maki2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A period-five single-heap game refutes the proposed necessary condition for least subtraction sets.",
        H("A least subtraction set with a nonzero difference"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Module + ".claim"),
                H("Maki's necessary condition"), StatementSource.FromAuthor(Disp(Claim())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Theorem 2.1 gives realizes(W,S): S excludes zero and a position lies outside W "
                    + "exactly when it is the sum of a position in W and a move in S. "
                    + "The set allowed(W) contains a vector m precisely when no two elements a,b of W "
                    + "satisfy a = b + m. The subset condition states that S is least among all sets "
                    + "realizing W. Conjecture 4.2 asserts the displayed singleton equality.")))),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Module + ".result"),
                H("A one-heap refutation"), StatementSource.FromAuthor(Disp(Seq(Neg, Sp, F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Maki uses the P-position residues zero and one modulo five in the example after "
                    + "Theorem 4.3, where Conjecture 4.2 implies that no least move set exists. "
                    + "For this same set of P-positions, take moves two and three. "
                    + "The two translates cover exactly the other three residues. Every set realizing W "
                    + "must contain two to cover heap two and three to cover heap four. "
                    + "Move one would take heap one to zero, and move four would take heap five to one. "
                    + "Those pairs of P-positions forbid the two alternative moves. Two is allowed because "
                    + "no two P-positions differ by two. The move three minus the allowed move two "
                    + "gives the P-position one, violating the proposed singleton equality."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("maki-2026-least-subtraction-set"), ResolutionKind.Refuted)))));

    private static Formula Claim()
    {
        var d = F.Id("d");
        var wSet = F.Id("W");
        var sSet = F.Id("S");
        var u = F.Id("U");
        var w = F.Id("w");
        var s = F.Id("s");
        var m = F.Id("m");
        var zero = D(0);
        var board = Par(Seq(Call("Fin", d), To, Sp, Mathbb, Grp(F.Id("N"))));
        var setType = Call("Set", board);
        var least = Par(All(u, setType,
            Seq(Call("realizes", wSet, u), Implies, Sp, sSet, Subseteq, Sp, u)));
        var difference = Seq(OpenBrace, Sp, w, Mid, Sp, Member(w, wSet), Land, Sp,
            Par(Some(s, board, Seq(Member(s, sSet), Land, Sp,
                Par(Some(m, board, Seq(Member(m, Call("allowed", wSet)), Land, Sp, s, Eq, w, Plus, m)))))),
            CloseBrace);
        return Seq(F.Id("claim"), Eq, Par(All(d, Seq(Mathbb, Grp(F.Id("N"))),
            Seq(zero, Lt, d, Implies, Sp, All(wSet, setType, All(sSet, setType,
                Seq(Call("realizes", wSet, sSet), Implies, Sp, least, Implies, Sp, difference,
                    Eq, new Formula.SetLiteral([zero]))))))));
    }

    private static Formula Par(Formula body) => Seq(Open, body, Close);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, Par(Seq(variable, Colon, type)), Comma, Sp, body);

    private static Formula Some(Formula variable, Formula type, Formula body) =>
        Seq(Exists, Sp, Par(Seq(variable, Colon, type)), Comma, Sp, body);

    private static Formula Member(Formula value, Formula set) => Seq(value, InMacro, Sp, set);
}

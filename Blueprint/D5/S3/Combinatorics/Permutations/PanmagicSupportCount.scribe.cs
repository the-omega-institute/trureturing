using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutations;

internal sealed class PanmagicSupportCountDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutations/PanmagicSupportCount.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/koshkinlee2025panmagic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Count the frequency pairs produced by affine panmagic slopes in residue rings.",
        H("Counting the affine panmagic frequency support"),
        Blocks(
            Node("Allowed", "Allowed slopes", DescribeRole.Definition,
                OverRing(All("a", R, Seq(Call("Allowed", A), Sp, Iff, Sp,
                    Call("IsUnit", A), Sp, Land, Sp, Call("IsUnit", Seq(A, Minus, D(1))),
                    Sp, Land, Sp, Call("IsUnit", Seq(A, Plus, D(1)))))),
                "The slope and both of its neighbors are units."),
            Node("Support", "Supported frequency pairs", DescribeRole.Definition,
                OverRing(All("r", R, All("s", R, Seq(Open, F.Id("r"), Comma, F.Id("s"), Close,
                    Sp, InMacro, Sp, Call("Support", R), Sp, Iff, Sp,
                    new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("a"), R,
                        Seq(Call("Allowed", A), Sp, Land, Sp, F.Id("r"), Sp, Eq, Sp,
                            Minus, Open, A, F.Id("s"), Close)))))),
                "The coordinates are ordered with the column frequency first. The witness is an allowed slope in the same ring."),
            Node("localFactor", "The factor at a prime power", DescribeRole.Definition,
                All("p", Nat, All("e", Nat, Seq(Call("localFactor", P, E), Sp, Eq, Sp,
                    D(1), Sp, Plus, Sp, Open, P, Minus, D(1), Close, Open, P, Minus, D(3), Close,
                    Sum, Underscore, Grp(D(0), Sp, Le, Sp, F.Id("j"), Sp, Lt, Sp, E),
                    Sp, P, Caret, Grp(D(2), F.Id("j"))))),
                "The expression uses natural-number subtraction. In the factorization theorem p is prime and at least five."),
            Node("support_card_factorization", "The number of frequency pairs factors over prime powers",
                DescribeRole.Theorem, Factorization(),
                "In a prime-power modulus the pairs with unit second coordinate are in bijection with the choices of that unit and of the slope. Pairs with nonunit second coordinate arise by multiplication by the prime from the support at the previous power. The count starts with one pair at modulus one. For coprime moduli the Chinese remainder theorem combines both the local frequency pairs and their local slope witnesses.")),
        []));

    private static Formula R => F.Id("R");
    private static Formula A => F.Id("a");
    private static Formula P => F.Id("p");
    private static Formula E => F.Id("e");
    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula OverRing(Formula body) =>
        All("R", F.Id("Type"), Seq(OpenBracket, Call("CommRing", R), CloseBracket, Sp, body));

    private static Formula Factorization()
    {
        Formula n = F.Id("n");
        return All("n", Nat, Seq(Open, n, Sp, Neq, Sp, D(0), Sp, Land, Sp,
            new Formula.Not(Seq(Open, D(2), Sp, Mid, Sp, n, Close)), Sp, Land, Sp,
            new Formula.Not(Seq(Open, D(3), Sp, Mid, Sp, n, Close)), Close, Sp, Implies, Sp,
            Call("card", Call("Support", Call("ZMod", n))), Sp, Eq, Sp,
            Prod, Underscore, Grp(P, Sp, InMacro, Sp, Call("primeFactors", n)),
            Sp, Call("localFactor", P, Call("factorization", n, P))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static DocumentBlock Node(string declaration, string title, DescribeRole role, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create("panmagic-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}

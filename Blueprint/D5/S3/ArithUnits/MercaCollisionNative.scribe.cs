using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ArithUnits;

internal sealed class MercaCollisionNativeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ArithUnits/MercaCollisionNative.";
    private static readonly Formula R = F.Id("r"), E = F.Id("ell"), H = F.Id("h"),
        K = F.Id("K"), X = F.Id("x");

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Units(Formula n) => Seq(Open, Seq(Mathbb, Grp(F.Id("Z")), Slash,
        n, Seq(Mathbb, Grp(F.Id("Z")))), Close, Caret, Grp(Times));
    private static Formula Call(string name, params Formula[] args) =>
        Seq(Operatorname, Grp(F.Id(name)), Open, Sep(args), Close);
    private static Formula Sep(Formula[] args) => Seq(System.Linq.Enumerable.ToArray(
        System.Linq.Enumerable.SelectMany(args, (a, i) =>
            i == 0 ? new[] { a } : new[] { Comma, Sp, a })));
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, F.Id(name), Colon, type, Close, Comma, Sp, body);
    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Chinese remainder equivalence on actual unit groups restricts the prime-extension "
            + "comap subgroup to the product of its local subgroup and the new-prime unit group.",
        H("Native CRT restriction for prime-extension collision subgroups"),
        Blocks(
            Paragraph(Text("All groups here are the actual unit groups of ZMod. The reduction map "
                + "is the canonical units map from modulus r ell to modulus r. A subgroup K is "
                + "transported through the Chinese remainder equivalence and its comap is identified "
                + "with K times the full unit group at ell.")),
            Node("crt-units", "CRT equivalence on units", "crtUnits", DefinitionFormula(),
                "For coprime r and ell, crtUnits is the multiplicative equivalence obtained from "
                    + "the Chinese remainder ring equivalence followed by the native product-units equivalence.",
                DescribeRole.Definition),
            Node("first-coordinate", "CRT first coordinate is reduction", "crtUnits_fst_reduceUnits",
                FirstCoordinateFormula(),
                "The first CRT coordinate of a unit is exactly its canonical reduction modulo r.",
                DescribeRole.Theorem),
            Node("map-product", "The comap maps to a product subgroup", "crt_comap_map_prod",
                MapProductFormula(),
                "The image of the actual comap subgroup is K times the top subgroup of the new-prime units.",
                DescribeRole.Theorem),
            Node("equiv-product", "Native restricted CRT equivalence", "crt_comap_equiv_prod",
                EquivProductFormula(),
                "The restricted comap subgroup is multiplicatively equivalent to K times the full unit group at ell.",
                DescribeRole.Definition),
            Node("cardinality", "Prime-extension comap cardinality", "crt_comap_card",
                CardFormula(),
                "When ell is prime, the restricted comap has cardinality equal to the cardinality of K times ell minus one.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string title, string declaration, Formula formula,
        string prose, DescribeRole role) => Describe.Lean(
        DescribeId.Create("merca-collision-native-" + id),
        DeclarationHandle.Create(Prefix + declaration), H(title),
        StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);

    private static Formula DefinitionFormula() =>
        All("r", Nat, All("ell", Nat,
            All("h", Call("Coprime", R, E),
                Eq(Call("crtUnits", H),
                    Call("trans",
                        Call("unitsMapEquiv", Call("chineseRemainder", H)),
                        Call("prodUnits"))))));

    private static Formula FirstCoordinateFormula() =>
        All("r", Nat, All("ell", Nat,
            All("h", Call("Coprime", R, E), All("x", Units(Seq(R, Times, Sp, E)),
                Eq(Call("fst", Call("crtUnits", H, X)),
                    Call("reduceUnits", R, E, X))))));

    private static Formula MapProductFormula() =>
        All("r", Nat, All("ell", Nat,
            All("h", Call("Coprime", R, E), All("K", Call("Subgroup", Units(R)),
                Eq(Call("map", Call("comap", Call("reduceUnits", R, E), K),
                        Call("crtUnits", H)),
                    Call("prod", K, Call("top", Units(E))))))));

    private static Formula EquivProductFormula() =>
        All("r", Nat, All("ell", Nat,
            All("h", Call("Coprime", R, E), All("K", Call("Subgroup", Units(R)),
                Seq(Call("crtComapEquivProd", H, K), Colon, Sp,
                    Call("MulEquiv",
                        Call("comap", Call("reduceUnits", R, E), K),
                        Seq(K, Times, Sp, Units(E))))))));

    private static Formula CardFormula() =>
        All("r", Nat, All("ell", Nat,
            Implies(Call("Prime", E), All("h", Call("Coprime", R, E),
                All("K", Call("Subgroup", Units(R)),
                    Eq(Call("card", Call("comap", Call("reduceUnits", R, E), K)),
                        Seq(Call("card", K), Times, Sp, Open, E, Minus, D(1), Close)))))));
}

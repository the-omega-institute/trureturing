using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ResidueRings;

internal sealed class MesyanConstantSumsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/ResidueRings/MesyanConstantSums";
    private const string Source = "D5/L/ArithUnits/mesyan2026quantales";
    private const string Criterion =
        "D5/S3/Arith/ResidueRings/MesyanCancellative.product_unit_iff_eq_cyclicPreservingMultipliers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The category classification for the constant-nonzero-sum subclass of Mesyan's Question 36.",
        H("Constant sums and categories with zero morphisms"),
        Blocks(
            Paragraph(Text("Use Definition 4 of Mesyan's paper, arXiv:2611.31109v1. "
                + "The product of additive submonoids consists of positive finite sums of ordered products. "
                + "The one-term product of two zeros supplies zero. In this subclass of Question 36, "
                + "the carrier is an associative, possibly nonunital semiring and the sum of any two "
                + "nonzero elements is a fixed nonzero t. "), Ref(Source), Text(".")),
            Describe.Lean(
                DescribeId.Create("mesyan-constant-sums-category-model"),
                DeclarationHandle.Create(Module + ".CategoryModel"),
                H("The category model"),
                StatementSource.FromAuthor(Disp(Bind(Forall, "J", Id("Type"), Seq(
                    CategoryInstances, Call("CategoryModel", J), Sp, Colon, Sp, Id("Type"))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The carrier adjoins two distinct elements 0 and t to the nonzero "
                        + "arrows of a category with zero morphisms. Addition has identity 0, and any "
                        + "two elements other than 0 add to t. Multiplication absorbs 0 on both sides. "
                        + "An element other than 0 multiplied by t on either side gives t. "
                        + "For nonzero arrows f and g, the product is their composite in written "
                        + "order when their endpoints match and the composite is nonzero. "
                        + "Incompatible endpoints and zero composites both give t.")),
                    Paragraph(Text("For three arrows, matching intermediate endpoints reduce "
                        + "associativity to the category law, including when an intermediate "
                        + "composite is zero since composition absorbs zero morphisms. If either "
                        + "intermediate pair fails to match, both parenthesizations give t. "
                        + "Distributivity follows from the constant sum and the closure of elements "
                        + "other than 0 under multiplication."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mesyan-constant-sums-model-unit"),
                DeclarationHandle.Create(Module + ".category_model_spec"),
                H("The unit of the category model"),
                StatementSource.FromAuthor(ModelStatement()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(Source)),
                Blocks(
                    Paragraph(Text("Write A for the category model of J, t for its adjoined common "
                        + "sum, and i(j) for the model element of the nonzero identity arrow of j. "
                        + "The product unit contains exactly 0, t, and the i(j). To see this, apply "),
                        Ref(Criterion), Text(". Testing a cyclic-preserving arrow against the identity "
                            + "at its source forces it to be that identity. Conversely, each identity "
                            + "acts on each arrow as the arrow itself or t. The two endpoint identities "
                            + "fix an arrow on their respective sides, and 0 and t are fixed by themselves.")),
                    Paragraph(Text("A global multiplicative identity must be a cyclic-preserving "
                        + "multiplier and must fix every identity arrow. Distinct identity arrows "
                        + "multiply to t, so there can be at most one object. A sole object's identity "
                        + "fixes every arrow. For the empty category there are only 0 and t, and t is "
                        + "the multiplicative identity. Two objects with only zero morphisms and their "
                        + "nonzero identities give a four-element semiring with a product unit."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mesyan-question-thirty-six-constant-sums-classification"),
                DeclarationHandle.Create(Module + ".product_unit_iff_category"),
                H("Classification of the constant-nonzero-sum class"),
                StatementSource.FromAuthor(ClassificationStatement()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(Source)),
                Blocks(
                    Paragraph(Text("The object type J and its hom types lie in the same universe as R. "
                        + "The dependent zero and identity notation uses the chosen category structure c "
                        + "and its zero-morphism data z. These also determine the model A(J,c,z) and its "
                        + "common sum t(J,c,z). Here i(j) is the arrow constructor applied to the identity "
                        + "of j with the proof that this identity is nonzero. The equivalence p preserves "
                        + "zero, addition and multiplication, and sends t to t(J,c,z).")),
                    Paragraph(Text("Use "), Ref(Criterion), Text(" to obtain local fixers from the "
                        + "cyclic-preserving multipliers. An additive endomorphism that is nonzero "
                        + "on just one nonzero input fixes t by evaluating the doubled input. "
                        + "The identity 2x = t then forces its value on every nonzero input to be "
                        + "nonzero. A fixing product for t supplies an initial nonzero product, and "
                        + "applying this argument to left and right multiplication allows both factors "
                        + "to vary. It also makes t absorbing on those factors.")),
                    Paragraph(Text("The objects are the cyclic-preserving multipliers other than "
                        + "0 and t. The multiples of a nonzero x are 0, x and t. Consequently, "
                        + "two distinct objects multiply to t in either order. Their local "
                        + "fixers imply their idempotence, and orthogonality and associativity give "
                        + "each element outside {0, t} unique left and right fixing objects. "
                        + "Between two objects the homs are the nonzero elements of R fixed by the "
                        + "two specified objects on their respective sides, with t the zero "
                        + "morphism. Composition is multiplication in written order. When the "
                        + "two middle objects differ, their product is t and this forces the "
                        + "product of the arrows to be t. The endpoint uniqueness supplies the "
                        + "bijection and the multiplication rule gives its multiplicativity. "
                        + "Transporting the model's unit laws through the equivalence gives the converse."))),
                DescribeRole.Theorem))));

    private static Formula Id(string name) => F.Id(name);
    private static Formula J => Id("J");
    private static Formula R => Id("R");
    private static Formula T => Id("t");
    private static Formula X => Id("x");
    private static Formula E => Id("E");
    private static Formula Zero => D(0);
    private static Formula CategoryInstances => Seq(
        Instance(Call("Category", J)), Comma, Sp, Instance(Call("HasZeroMorphisms", J)), Comma, Sp);

    private static Formula Parens(Formula body) => Seq(Open, body, Close);
    private static Formula Bind(Formula quantifier, string name, Formula type, Formula body) =>
        Seq(quantifier, Sp, Open, Id(name), Colon, Sp, type, Close, Comma, Sp, body);
    private static Formula Call(string name, Formula argument) => Seq(Id(name), Open, argument, Close);
    private static Formula Instance(Formula body) => Seq(OpenBracket, body, CloseBracket);
    private static Formula Binary(Formula left, Formula op, Formula right) => Seq(left, Sp, op, Sp, right);
    private static Formula EqTo(Formula left, Formula right) => Binary(left, Eq, right);
    private static Formula Mul(Formula left, Formula right) => Binary(left, Cdot, right);
    private static Formula And(Formula left, Formula right) => Binary(left, Land, right);
    private static Formula Or(Formula left, Formula right) => Binary(left, Lor, right);
    private static Formula Iff(Formula left, Formula right) => Binary(left, Leftrightarrow, right);
    private static Formula Implies(Formula left, Formula right) => Binary(left, Rightarrow, right);
    private static Formula In(Formula left, Formula right) => Binary(left, InMacro, right);
    private static Formula Nonzero(Formula x) => Binary(x, Neq, Zero);
    private static Formula Submonoids(Formula carrier) => Seq(Id("AddSubmonoid"), Sp, carrier);
    private static Formula Model => Call("A", J);
    private static Formula ModelTop => Call("t", J);
    private static Formula AtMostOne => Call("Subsingleton", J);

    private static Formula ConstantSum(Formula carrier, Formula top) =>
        Bind(Forall, "x", carrier, Bind(Forall, "y", carrier, Implies(Nonzero(X),
            Implies(Nonzero(Id("y")), EqTo(Binary(X, Plus, Id("y")), top)))));

    private static Formula Fixes(Formula e, Formula x) =>
        And(EqTo(Mul(e, x), x), EqTo(Mul(x, e), x));

    private static Formula ProductUnit(Formula carrier) =>
        Bind(Forall, "M", Submonoids(carrier), Fixes(E, Id("M")));

    private static Formula IdentityExists(Formula carrier) =>
        Bind(Exists, "e", carrier, Bind(Forall, "x", carrier, Fixes(Id("e"), X)));

    private static Formula UnitCarrier(Formula carrier, Formula modelValue, Formula top)
        => Bind(Forall, "x", carrier, Iff(In(X, E), Or(EqTo(modelValue, Zero),
            Or(EqTo(modelValue, top), Parens(Bind(Exists, "j", J,
                EqTo(modelValue, Call("i", Id("j")))))))));

    private static Formula ModelStatement()
    {
        Formula productUnit = Parens(Bind(Forall, "E", Submonoids(Model),
            Iff(Parens(ProductUnit(Model)), Parens(UnitCarrier(Model, X, ModelTop)))));
        Formula existsUnit = Parens(Bind(Exists, "E", Submonoids(Model), ProductUnit(Model)));
        Formula emptyIdentity = Parens(Implies(Call("IsEmpty", J),
            Bind(Forall, "x", Model, Fixes(ModelTop, X))));
        Formula body = And(Nonzero(ModelTop), And(Parens(ConstantSum(Model, ModelTop)),
            And(existsUnit, And(productUnit,
                And(Parens(Iff(Parens(IdentityExists(Model)), AtMostOne)), emptyIdentity)))));
        return Disp(Bind(Forall, "J", Id("Type"), Seq(CategoryInstances,
            Implies(Parens(Bind(Forall, "j", J, Nonzero(Call("id", Id("j"))))), body))));
    }

    private static Formula ClassificationStatement()
    {
        Formula structureArguments = Seq(J, Comma, Sp, Id("c"), Comma, Sp, Id("z"));
        Formula categoryModel = Call("A", structureArguments);
        Formula categoryTop = Call("t", structureArguments);
        Formula representation = Bind(Exists, "J", Id("Type"),
            Bind(Exists, "c", Call("Category", J), Bind(Exists, "z", Call("HasZeroMorphisms", J),
                Bind(Exists, "p", Call("RingEquiv", Seq(R, Comma, Sp, categoryModel)),
                    And(Parens(Bind(Forall, "j", J, Nonzero(Call("id", Id("j"))))),
                        And(EqTo(Call("p", T), categoryTop),
                            And(Parens(UnitCarrier(R, Call("p", X), categoryTop)),
                                Parens(Iff(Parens(IdentityExists(R)), AtMostOne)))))))));
        return Disp(Bind(Forall, "R", Id("Type"), Seq(Instance(Call("NonUnitalSemiring", R)), Comma, Sp,
            Bind(Forall, "t", R, Implies(Nonzero(T), Implies(Parens(ConstantSum(R, T)),
                Bind(Forall, "E", Submonoids(R), Iff(Parens(ProductUnit(R)), Parens(representation)))))))));
    }
}

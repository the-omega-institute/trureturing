using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.OrderFreeInnovations;

internal sealed class InnovationProductDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.";
    private static readonly LibraryNoteRef Gantmacher =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/gantmacher1959gramian");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The part of a vector that is orthogonal to a subspace, its relative length, and the product of "
        + "these relative lengths along a list of vectors.",
        H("Relative lengths of residuals and Gram determinants"),
        Blocks(
            Paragraph(
                Text("Let "),
                M(F.Id("K")),
                Text(" be a field, let "),
                M(F.Id("V")),
                Text(" be a vector space over "),
                M(F.Id("K")),
                Text(", and let "),
                M(F.Id("B")),
                Text(" be a symmetric bilinear form on "),
                M(F.Id("V")),
                Text(". Write "),
                M(
                    F.Id("q"), Open, F.Id("x"), Close, Sp, Eq, Sp, F.Id("B"), Open, F.Id("x"), Comma, Sp, F.Id("x"),
                    Close),
                Text(". The form is called anisotropic if "),
                M(F.Id("q"), Open, F.Id("x"), Close, Sp, Neq, Sp, D(0)),
                Text(" for every "),
                M(F.Id("x"), Sp, Neq, Sp, D(0)),
                Text(". An example is the dot product on "),
                M(F.Id("K"), Caret, Grp(F.Id("n"))),
                Text(" over an ordered field, or a nonzero multiple of it. The space "),
                M(F.Id("V")),
                Text(" may have infinite dimension. All theorems below assume that "),
                M(F.Id("B")),
                Text(" is anisotropic.")),
            Definition("IsResidual", "Residual of a vector", IsResidualFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("So "),
                    M(F.Id("x")),
                    Text(" is the sum of a vector of "),
                    M(F.Id("U")),
                    Text(" and the vector "),
                    M(F.Id("r")),
                    Text(", which is orthogonal to "),
                    M(F.Id("U")),
                    Text("."))),
            Definition("residual", "The residual as a function", ResidualFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("If there are residuals, "),
                    M(Op("res"), Underscore, Grp(F.Id("U")), Open, F.Id("x"), Close),
                    Text(" is one of them. The first theorem shows that there is exactly one if "),
                    M(F.Id("B")),
                    Text(" is symmetric and anisotropic and "),
                    M(F.Id("U")),
                    Text(" has finite dimension."))),
            Definition("innovation", "Innovation of a vector", InnovationFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Division by zero gives zero, so "),
                    M(F.Id("t"), Open, D(0), Sp, Mid, Sp, F.Id("U"), Close, Sp, Eq, Sp, D(0)),
                    Text(". For the dot product on a real space, "),
                    M(F.Id("t"), Open, F.Id("x"), Sp, Mid, Sp, F.Id("U"), Close),
                    Text(" is the square of the sine of the angle between "),
                    M(F.Id("x")),
                    Text(" and "),
                    M(F.Id("U")),
                    Text(". The value does not change if "),
                    M(F.Id("x")),
                    Text(" is multiplied by a nonzero element of "),
                    M(F.Id("K")),
                    Text("."))),
            Definition("innovations", "Innovations of a list", InnovationsFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(Open, Close),
                    Text(" is the empty list and "),
                    M(Open, F.Id("x"), Comma, Sp, F.Id("L"), Close),
                    Text(" is the list with first entry "),
                    M(F.Id("x")),
                    Text(" followed by "),
                    M(F.Id("L")),
                    Text(". Each vector is compared with the span of "),
                    M(F.Id("U")),
                    Text(" and all earlier vectors."))),
            Definition("Admissible", "Independent lists", AdmissibleFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Independence refers to the list "),
                    M(
                        F.Id("o"), Comma, Sp, F.Id("x"), Underscore, Grp(D(1)), Comma, Sp, Dot, Dot, Dot, Comma, Sp,
                        F.Id("x"), Underscore, Grp(F.Id("n"))),
                    Text(", so a repeated entry makes it dependent."))),
            Definition("gramRatio", "Gram ratio", GramRatioFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("For the dot product on a real space the determinant is the square of the volume of "
                        + "the parallelepiped spanned by "),
                    M(
                        F.Id("o"), Comma, Sp, F.Id("x"), Underscore, Grp(D(1)), Comma, Sp, Dot, Dot, Dot, Comma, Sp,
                        F.Id("x"), Underscore, Grp(F.Id("n"))),
                    Text(", and the denominator is the square of the product of the lengths of its edges."))),
            Theorem("isResidual_iff_eq_residual", "Existence and uniqueness of the residual", IsResidualIffEqResidualFormula(), AssessedProvenance.FromLiterature(Gantmacher),
                Paragraph(
                    Text("The restriction of "),
                    M(F.Id("B")),
                    Text(" to "),
                    M(F.Id("U")),
                    Text(" is anisotropic and therefore nondegenerate, so "),
                    M(F.Id("U")),
                    Text(" and its orthogonal complement together span "),
                    M(F.Id("V")),
                    Text(". Two residuals of the same vector differ by a vector of "),
                    M(F.Id("U")),
                    Text(" that is orthogonal to "),
                    M(F.Id("U")),
                    Text(", which must be zero. For the dot product on a real or complex space this is the "
                        + "usual orthogonal projection."))),
            Theorem("innovation_values", "Values of one innovation", InnovationValuesFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The innovation vanishes if nothing in "),
                    M(F.Id("x")),
                    Text(" is new, and it is "),
                    M(D(1)),
                    Text(" if "),
                    M(F.Id("x")),
                    Text(" is orthogonal to "),
                    M(F.Id("U")),
                    Text(". The last formula computes all values, because every vector has the form "),
                    M(F.Id("u"), Sp, Plus, Sp, F.Id("r")),
                    Text(". It is the definition together with the Pythagorean identity "),
                    M(
                        F.Id("q"), Open, F.Id("u"), Sp, Plus, Sp, F.Id("r"), Close, Sp, Eq, Sp, F.Id("q"), Open,
                        F.Id("u"), Close, Sp, Plus, Sp, F.Id("q"), Open, F.Id("r"), Close),
                    Text("."))),
            Theorem("innovation_exchange", "Exchange of two vectors", InnovationExchangeFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Adding a direction "),
                    M(F.Id("p")),
                    Text(" to the known subspace multiplies the innovation of "),
                    M(F.Id("x")),
                    Text(" by a factor. This factor is the innovation of "),
                    M(F.Id("p")),
                    Text(" after "),
                    M(F.Id("x")),
                    Text(" has been added. If "),
                    M(F.Id("x")),
                    Text(" is also nonzero and orthogonal to "),
                    M(F.Id("U")),
                    Text(", then "),
                    M(F.Id("t"), Open, F.Id("x"), Sp, Mid, Sp, F.Id("U"), Close, Sp, Eq, Sp, D(1)),
                    Text(" and the identity says that the two innovations are equal.")),
                Paragraph(
                    Text("Let "),
                    M(F.Id("r")),
                    Text(" be the residual of "),
                    M(F.Id("x")),
                    Text(" against "),
                    M(F.Id("U")),
                    Text(". If "),
                    M(F.Id("r"), Sp, Eq, Sp, D(0)),
                    Text(", both sides vanish. Otherwise the residual of "),
                    M(F.Id("x")),
                    Text(" against "),
                    M(F.Id("U"), Sp, Plus, Sp, F.Id("K"), Sp, F.Id("p")),
                    Text(" is "),
                    M(
                        F.Id("r"), Sp, Minus, Sp, Open, F.Id("B"), Open, F.Id("r"), Comma, Sp, F.Id("p"), Close, Sp,
                        Slash, Sp, F.Id("q"), Open, F.Id("p"), Close, Close, Sp, F.Id("p")),
                    Text(", whose value under "),
                    M(F.Id("q")),
                    Text(" is "),
                    M(
                        F.Id("q"), Open, F.Id("r"), Close, Sp, Minus, Sp, F.Id("B"), Open, F.Id("r"), Comma, Sp,
                        F.Id("p"), Close, Caret, Grp(D(2)), Sp, Slash, Sp, F.Id("q"), Open, F.Id("p"), Close),
                    Text(". The residual of "),
                    M(F.Id("p")),
                    Text(" against "),
                    M(F.Id("U"), Sp, Plus, Sp, F.Id("K"), Sp, F.Id("x")),
                    Text(" is "),
                    M(
                        F.Id("p"), Sp, Minus, Sp, Open, F.Id("B"), Open, F.Id("r"), Comma, Sp, F.Id("p"), Close, Sp,
                        Slash, Sp, F.Id("q"), Open, F.Id("r"), Close, Close, Sp, F.Id("r")),
                    Text(" in the same way. Hence both sides equal "),
                    M(
                        Open, F.Id("q"), Open, F.Id("r"), Close, Sp, Minus, Sp, F.Id("B"), Open, F.Id("r"), Comma, Sp,
                        F.Id("p"), Close, Caret, Grp(D(2)), Sp, Slash, Sp, F.Id("q"), Open, F.Id("p"), Close, Close,
                        Sp, Slash, Sp, F.Id("q"), Open, F.Id("x"), Close),
                    Text("."))),
            Theorem("prod_innovations", "Product of the innovations", ProdInnovationsFormula(), AssessedProvenance.FromLiterature(Gantmacher),
                Paragraph(
                    Text("Subtracting from each vector a combination of the earlier ones turns the matrix of "
                        + "products into a diagonal matrix without changing its determinant. The diagonal "
                        + "entries are "),
                    M(F.Id("q"), Open, F.Id("o"), Close),
                    Text(" and the numbers "),
                    M(F.Id("q"), Open, F.Id("r"), Underscore, Grp(F.Id("i")), Close),
                    Text(", where "),
                    M(F.Id("r"), Underscore, Grp(F.Id("i"))),
                    Text(" is the residual of "),
                    M(F.Id("x"), Underscore, Grp(F.Id("i"))),
                    Text(" against the span of the earlier vectors. Dividing by "),
                    M(F.Id("q"), Open, F.Id("o"), Close),
                    Text(" and all "),
                    M(F.Id("q"), Open, F.Id("x"), Underscore, Grp(F.Id("i")), Close),
                    Text(" gives the product of the innovations if all "),
                    M(F.Id("x"), Underscore, Grp(F.Id("i"))),
                    Text(" are nonzero. If some "),
                    M(F.Id("x"), Underscore, Grp(F.Id("i"))),
                    Text(" is zero, both sides vanish.")),
                Paragraph(
                    Text("The left side seems to depend on the order of the list, but the right side does "
                        + "not. So the product of the innovations is the same in every order. This is the "
                        + "simplest function of the innovations with this property."))),
            Theorem("innovations_mem_Icc", "Positive forms over an ordered field", InnovationsMemIccFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Positive means that "),
                    M(F.Id("q"), Open, F.Id("x"), Close, Sp, Gt, Sp, D(0)),
                    Text(" for every "),
                    M(F.Id("x"), Sp, Neq, Sp, D(0)),
                    Text(". If "),
                    M(F.Id("x"), Sp, Eq, Sp, F.Id("u"), Sp, Plus, Sp, F.Id("r")),
                    Text(" with "),
                    M(F.Id("u"), Sp, InMacro, Sp, F.Id("U")),
                    Text(" and "),
                    M(F.Id("r")),
                    Text(" orthogonal to "),
                    M(F.Id("U")),
                    Text(", then "),
                    M(F.Id("q"), Open, F.Id("r"), Close),
                    Text(" lies between "),
                    M(D(0)),
                    Text(" and "),
                    M(
                        F.Id("q"), Open, F.Id("u"), Close, Sp, Plus, Sp, F.Id("q"), Open, F.Id("r"), Close, Sp, Eq,
                        Sp, F.Id("q"), Open, F.Id("x"), Close),
                    Text(". The product of the innovations is positive exactly if none of them vanishes."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) => "innovation-product-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula IsResidualFormula() => Seq(
            Forall, Sp, F.Id("B"), Sp, Colon, Sp, F.Id("V"), Sp, Times, Sp, F.Id("V"), Sp, To, Sp, F.Id("K"), Sp,
            Op("bilinear"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("U"), Sp, Subseteq, Sp, F.Id("V"), Sp,
            Op("subspace"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("x"), Comma, Sp, F.Id("r"), Sp, InMacro, Sp,
            F.Id("V"), Comma, Sp, Quad, Sp, Op("R"), Underscore, Grp(F.Id("U")), Open, F.Id("x"), Comma, Sp,
            F.Id("r"), Close, Sp, Iff, Sp, F.Id("x"), Sp, Minus, Sp, F.Id("r"), Sp, InMacro, Sp, F.Id("U"), Sp, Land,
            Sp, Open, Forall, Sp, F.Id("u"), Sp, InMacro, Sp, F.Id("U"), Comma, Sp, Quad, Sp, F.Id("B"), Open,
            F.Id("u"), Comma, Sp, F.Id("r"), Close, Sp, Eq, Sp, D(0), Close);

    private static Formula ResidualFormula() => Seq(
            Forall, Sp, F.Id("B"), Sp, Colon, Sp, F.Id("V"), Sp, Times, Sp, F.Id("V"), Sp, To, Sp, F.Id("K"), Sp,
            Op("bilinear"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("U"), Sp, Subseteq, Sp, F.Id("V"), Sp,
            Op("subspace"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Quad,
            Sp, Open, Open, Exists, Sp, F.Id("r"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Quad, Sp, Op("R"),
            Underscore, Grp(F.Id("U")), Open, F.Id("x"), Comma, Sp, F.Id("r"), Close, Close, Sp, Implies, Sp, Op("R"),
            Underscore, Grp(F.Id("U")), Open, F.Id("x"), Comma, Sp, Op("res"), Underscore, Grp(F.Id("U")), Open,
            F.Id("x"), Close, Close, Close, Sp, Land, Sp, Open, Neg, Sp, Open, Exists, Sp, F.Id("r"), Sp, InMacro, Sp,
            F.Id("V"), Comma, Sp, Quad, Sp, Op("R"), Underscore, Grp(F.Id("U")), Open, F.Id("x"), Comma, Sp,
            F.Id("r"), Close, Close, Sp, Implies, Sp, Op("res"), Underscore, Grp(F.Id("U")), Open, F.Id("x"), Close,
            Sp, Eq, Sp, D(0), Close);

    private static Formula InnovationFormula() => Seq(
            Forall, Sp, F.Id("B"), Sp, Colon, Sp, F.Id("V"), Sp, Times, Sp, F.Id("V"), Sp, To, Sp, F.Id("K"), Sp,
            Op("bilinear"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("U"), Sp, Subseteq, Sp, F.Id("V"), Sp,
            Op("subspace"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Quad,
            Sp, F.Id("t"), Open, F.Id("x"), Sp, Mid, Sp, F.Id("U"), Close, Sp, Eq, Sp, Frac, Grp(F.Id("B"), Open,
            Op("res"), Underscore, Grp(F.Id("U")), Open, F.Id("x"), Close, Comma, Sp, Op("res"), Underscore,
            Grp(F.Id("U")), Open, F.Id("x"), Close, Close), Grp(F.Id("B"), Open, F.Id("x"), Comma, Sp, F.Id("x"),
            Close));

    private static Formula InnovationsFormula() => Seq(
            Forall, Sp, F.Id("B"), Sp, Colon, Sp, F.Id("V"), Sp, Times, Sp, F.Id("V"), Sp, To, Sp, F.Id("K"), Sp,
            Op("bilinear"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("U"), Sp, Subseteq, Sp, F.Id("V"), Sp,
            Op("subspace"), Comma, Sp, Quad, Sp, F.Id("t"), Underscore, Grp(F.Id("U")), Open, Open, Close, Close, Sp,
            Eq, Sp, Open, Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp,
            Quad, Sp, Forall, Sp, F.Id("L"), Sp, InMacro, Sp, Op("List"), Open, F.Id("V"), Close, Comma, Sp, Quad, Sp,
            F.Id("t"), Underscore, Grp(F.Id("U")), Open, Open, F.Id("x"), Comma, Sp, F.Id("L"), Close, Close, Sp, Eq,
            Sp, Open, F.Id("t"), Open, F.Id("x"), Sp, Mid, Sp, F.Id("U"), Close, Comma, Sp, F.Id("t"), Underscore,
            Grp(F.Id("U"), Sp, Plus, Sp, F.Id("K"), Sp, F.Id("x")), Open, F.Id("L"), Close, Close, Close);

    private static Formula AdmissibleFormula() => Seq(
            Forall, Sp, F.Id("o"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("L"), Sp,
            InMacro, Sp, Op("List"), Open, F.Id("V"), Close, Comma, Sp, Quad, Sp, Op("I"), Open, F.Id("o"), Comma, Sp,
            F.Id("L"), Close, Sp, Iff, Sp, Open, F.Id("o"), Comma, Sp, F.Id("L"), Close, Sp, Op("is"), Sp,
            Op("linearly"), Sp, Op("independent"));

    private static Formula GramRatioFormula() => Seq(
            Forall, Sp, F.Id("B"), Sp, Colon, Sp, F.Id("V"), Sp, Times, Sp, F.Id("V"), Sp, To, Sp, F.Id("K"), Sp,
            Op("bilinear"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("o"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Quad,
            Sp, Forall, Sp, F.Id("L"), Sp, Eq, Sp, Open, F.Id("x"), Underscore, Grp(D(1)), Comma, Sp, Dot, Dot, Dot,
            Comma, Sp, F.Id("x"), Underscore, Grp(F.Id("n")), Close, Sp, InMacro, Sp, Op("List"), Open, F.Id("V"),
            Close, Comma, Sp, Quad, Sp, F.Id("D"), Underscore, Grp(F.Id("o")), Open, F.Id("L"), Close, Sp, Eq, Sp,
            Frac, Grp(Op("det"), Sp, Open, F.Id("B"), Open, F.Id("x"), Underscore, Grp(F.Id("i")), Comma, Sp,
            F.Id("x"), Underscore, Grp(F.Id("j")), Close, Close, Underscore, Grp(D(0), Sp, Leq, Sp, F.Id("i"), Comma,
            Sp, F.Id("j"), Sp, Leq, Sp, F.Id("n"))), Grp(F.Id("B"), Open, F.Id("x"), Underscore, Grp(D(0)), Comma, Sp,
            F.Id("x"), Underscore, Grp(D(0)), Close, Sp, F.Id("B"), Open, F.Id("x"), Underscore, Grp(D(1)), Comma, Sp,
            F.Id("x"), Underscore, Grp(D(1)), Close, Sp, Dot, Dot, Dot, Sp, F.Id("B"), Open, F.Id("x"), Underscore,
            Grp(F.Id("n")), Comma, Sp, F.Id("x"), Underscore, Grp(F.Id("n")), Close), Sp, Quad, Sp, Open, F.Id("x"),
            Underscore, Grp(D(0)), Sp, Eq, Sp, F.Id("o"), Close);

    private static Formula IsResidualIffEqResidualFormula() => Seq(
            Forall, Sp, F.Id("B"), Sp, Colon, Sp, F.Id("V"), Sp, Times, Sp, F.Id("V"), Sp, To, Sp, F.Id("K"), Sp,
            Op("bilinear"), Comma, Sp, Op("symmetric"), Comma, Sp, Op("anisotropic"), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("U"), Sp, Subseteq, Sp, F.Id("V"), Sp, Op("subspace"), Sp, Op("of"), Sp, Op("finite"), Sp,
            Op("dimension"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("x"), Comma, Sp, F.Id("r"), Sp, InMacro, Sp,
            F.Id("V"), Comma, Sp, Quad, Sp, Op("R"), Underscore, Grp(F.Id("U")), Open, F.Id("x"), Comma, Sp,
            F.Id("r"), Close, Sp, Iff, Sp, F.Id("r"), Sp, Eq, Sp, Op("res"), Underscore, Grp(F.Id("U")), Open,
            F.Id("x"), Close);

    private static Formula InnovationValuesFormula() => Seq(
            Forall, Sp, F.Id("B"), Sp, Colon, Sp, F.Id("V"), Sp, Times, Sp, F.Id("V"), Sp, To, Sp, F.Id("K"), Sp,
            Op("bilinear"), Comma, Sp, Op("symmetric"), Comma, Sp, Op("anisotropic"), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("U"), Sp, Subseteq, Sp, F.Id("V"), Sp, Op("subspace"), Sp, Op("of"), Sp, Op("finite"), Sp,
            Op("dimension"), Comma, Sp, Quad, Sp, Open, Forall, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp,
            Quad, Sp, F.Id("t"), Open, F.Id("x"), Sp, Mid, Sp, F.Id("U"), Close, Sp, Eq, Sp, D(0), Sp, Iff, Sp,
            F.Id("x"), Sp, InMacro, Sp, F.Id("U"), Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("x"), Sp, InMacro, Sp,
            F.Id("V"), Comma, Sp, Quad, Sp, F.Id("x"), Sp, Neq, Sp, D(0), Sp, Implies, Sp, Open, F.Id("t"), Open,
            F.Id("x"), Sp, Mid, Sp, F.Id("U"), Close, Sp, Eq, Sp, D(1), Sp, Iff, Sp, Open, Forall, Sp, F.Id("u"), Sp,
            InMacro, Sp, F.Id("U"), Comma, Sp, Quad, Sp, F.Id("B"), Open, F.Id("u"), Comma, Sp, F.Id("x"), Close, Sp,
            Eq, Sp, D(0), Close, Close, Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("u"), Sp, InMacro, Sp, F.Id("U"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("r"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Quad, Sp, Open, Forall,
            Sp, F.Id("v"), Sp, InMacro, Sp, F.Id("U"), Comma, Sp, Quad, Sp, F.Id("B"), Open, F.Id("v"), Comma, Sp,
            F.Id("r"), Close, Sp, Eq, Sp, D(0), Close, Sp, Implies, Sp, F.Id("t"), Open, F.Id("u"), Sp, Plus, Sp,
            F.Id("r"), Sp, Mid, Sp, F.Id("U"), Close, Sp, Eq, Sp, Frac, Grp(F.Id("B"), Open, F.Id("r"), Comma, Sp,
            F.Id("r"), Close), Grp(F.Id("B"), Open, F.Id("u"), Comma, Sp, F.Id("u"), Close, Sp, Plus, Sp, F.Id("B"),
            Open, F.Id("r"), Comma, Sp, F.Id("r"), Close), Close);

    private static Formula InnovationExchangeFormula() => Seq(
            Forall, Sp, F.Id("B"), Sp, Colon, Sp, F.Id("V"), Sp, Times, Sp, F.Id("V"), Sp, To, Sp, F.Id("K"), Sp,
            Op("bilinear"), Comma, Sp, Op("symmetric"), Comma, Sp, Op("anisotropic"), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("U"), Sp, Subseteq, Sp, F.Id("V"), Sp, Op("subspace"), Sp, Op("of"), Sp, Op("finite"), Sp,
            Op("dimension"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("p"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Quad,
            Sp, F.Id("p"), Sp, Neq, Sp, D(0), Sp, Land, Sp, Open, Forall, Sp, F.Id("u"), Sp, InMacro, Sp, F.Id("U"),
            Comma, Sp, Quad, Sp, F.Id("B"), Open, F.Id("u"), Comma, Sp, F.Id("p"), Close, Sp, Eq, Sp, D(0), Close, Sp,
            Implies, Sp, Forall, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Quad, Sp, F.Id("t"), Open,
            F.Id("x"), Sp, Mid, Sp, F.Id("U"), Sp, Plus, Sp, F.Id("K"), Sp, F.Id("p"), Close, Sp, Eq, Sp, F.Id("t"),
            Open, F.Id("x"), Sp, Mid, Sp, F.Id("U"), Close, Sp, Cdot, Sp, F.Id("t"), Open, F.Id("p"), Sp, Mid, Sp,
            F.Id("U"), Sp, Plus, Sp, F.Id("K"), Sp, F.Id("x"), Close);

    private static Formula ProdInnovationsFormula() => Seq(
            Forall, Sp, F.Id("B"), Sp, Colon, Sp, F.Id("V"), Sp, Times, Sp, F.Id("V"), Sp, To, Sp, F.Id("K"), Sp,
            Op("bilinear"), Comma, Sp, Op("symmetric"), Comma, Sp, Op("anisotropic"), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("o"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Quad, Sp, F.Id("o"), Sp, Neq, Sp, D(0), Sp, Implies, Sp,
            Forall, Sp, F.Id("L"), Sp, InMacro, Sp, Op("List"), Open, F.Id("V"), Close, Comma, Sp, Quad, Sp, Prod,
            Underscore, Grp(F.Id("t"), Sp, InMacro, Sp, F.Id("t"), Underscore, Grp(F.Id("K"), Sp, F.Id("o")), Open,
            F.Id("L"), Close), Sp, F.Id("t"), Sp, Eq, Sp, F.Id("D"), Underscore, Grp(F.Id("o")), Open, F.Id("L"),
            Close, Sp, Land, Sp, Open, Op("I"), Open, F.Id("o"), Comma, Sp, F.Id("L"), Close, Sp, Iff, Sp, Open,
            Forall, Sp, F.Id("t"), Sp, InMacro, Sp, F.Id("t"), Underscore, Grp(F.Id("K"), Sp, F.Id("o")), Open,
            F.Id("L"), Close, Comma, Sp, Quad, Sp, F.Id("t"), Sp, Neq, Sp, D(0), Close, Close, Sp, Land, Sp, Open,
            Op("I"), Open, F.Id("o"), Comma, Sp, F.Id("L"), Close, Sp, Iff, Sp, F.Id("D"), Underscore, Grp(F.Id("o")),
            Open, F.Id("L"), Close, Sp, Neq, Sp, D(0), Close);

    private static Formula InnovationsMemIccFormula() => Seq(
            F.Id("K"), Sp, Op("ordered"), Sp, Implies, Sp, Forall, Sp, F.Id("B"), Sp, Colon, Sp, F.Id("V"), Sp, Times,
            Sp, F.Id("V"), Sp, To, Sp, F.Id("K"), Sp, Op("bilinear"), Comma, Sp, Op("symmetric"), Comma, Sp,
            Op("positive"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("o"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Quad,
            Sp, F.Id("o"), Sp, Neq, Sp, D(0), Sp, Implies, Sp, Forall, Sp, F.Id("L"), Sp, InMacro, Sp, Op("List"),
            Open, F.Id("V"), Close, Comma, Sp, Quad, Sp, Open, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, F.Id("t"),
            Underscore, Grp(F.Id("K"), Sp, F.Id("o")), Open, F.Id("L"), Close, Comma, Sp, Quad, Sp, D(0), Sp, Leq, Sp,
            F.Id("t"), Sp, Leq, Sp, D(1), Close, Sp, Land, Sp, Open, D(0), Sp, Lt, Sp, F.Id("D"), Underscore,
            Grp(F.Id("o")), Open, F.Id("L"), Close, Sp, Iff, Sp, Op("I"), Open, F.Id("o"), Comma, Sp, F.Id("L"),
            Close, Close);
}

using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class TightPAlgebraHopfRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");
    private static readonly LibraryNoteRef Representations =
        LibraryNoteRef.Create("D5/L/QuadraticForms/cabreracasado2024hopf");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five coordinate idempotents over F2 refute the tight p-algebra Hopf identification.",
        H("Tight universal p-algebras and the automorphism Hopf algebra"), Blocks(
            Definition("Involution", "Involution", InvolutionLaw(),
                "An involution on an associative commutative algebra is a linear, multiplicative endomorphism " +
                "whose square is the identity. The algebra may be nonunital.", Representations, InvolutionHomType()),
            Definition("pProduct", "Ordered four-coefficient product", ProductFormula(),
                "Section 4 uses four independently chosen coefficients on the ordered terms. " +
                "In particular the two terms with one involution can carry different coefficients.", Representations),
            Definition("RepresentsProduct", "Product representation", RepresentationFormula(),
                "The linear map carries each product in the source to the ordered four-term product in the target. " +
                "The condition quantifies over all ordered pairs.", Representations),
            Definition("IsTight", "Tight universal mapping property", TightFormula(),
                "Definition 3.2 and the preceding mapping property give the tight version. The distinguished map is " +
                "a representation. Every representation for the same coefficients into an associative commutative " +
                "algebra with involution factors uniquely by a linear multiplicative map. The factor map commutes " +
                "with the involutions and intertwines the representing maps. Targets may have units, which factor maps may disregard.", Representations),
            Definition("AdmitsFaithfulRepresentation", "Faithful representation", FaithfulFormula(),
                "There is a choice of four coefficients and an associative commutative target with involution " +
                "in which an injective linear map represents the product. The target involution, linear map and " +
                "representation law use the existentially bound structures on the target.", Representations),
            Node("RepresentsAut", "Hopf algebra representing the automorphism functor", DescribeRole.Definition,
                StatementSource.FromAuthor(Disp(PointsType())),
                "Over every commutative unital base algebra, the algebra maps from the Hopf algebra correspond " +
                "to all linear multiplicative automorphisms after extension of scalars. The correspondence takes " +
                "Hopf convolution to composition and commutes with change of scalars. The two formulas give the " +
                "map_mul and natural fields, respectively.", [Representations], MapMul(), Natural()),
            Definition("IsPerfect", "Perfect algebra", PerfectFormula(),
                "The linear span of the pair products is the whole algebra.", Survey),
            Node("claim", "Affirmative existence interpretation", DescribeRole.Definition,
                StatementSource.FromAuthor(Disp(Eq(N("claim"), ClaimFormula()))),
                "Question 38 in Section 2.2.5, “Hopf algebras and representations”, asks “For perfect evolution algebras of arbitrary " +
                "dimension, is a faithful tight p-algebra isomorphic to the Hopf algebra representing 𝐀𝐮𝐭(A)?” " +
                "The assertion treats every finite dimension over an arbitrary field, assuming a faithful associative " +
                "commutative representation for some coefficient quadruple. A natural basis has zero mixed products " +
                "in both orders. The conclusion asks for some coefficient quadruple whose tight representation is " +
                "injective and whose tight algebra is isomorphic to a Hopf algebra representing the full automorphism " +
                "functor. The involution, linear map, tightness condition and comparison map use the chosen " +
                "structures on the tight algebra. The isomorphism compares the underlying associative scalar algebras " +
                "and transports the unit of the Hopf algebra to the tight algebra.",
                [Survey, Representations], Judgment(N("claim"), N("Prop"))),
            Node("result", "Five coordinates over the two-element field", DescribeRole.Theorem,
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, N("claim")))),
                "In the five-coordinate algebra over the two-element field the basis vectors are pairwise orthogonal " +
                "idempotents. Their squares span the algebra, so it is perfect. The identity map with the identity " +
                "involution represents the ordinary multiplication faithfully. Every coordinate permutation gives " +
                "a distinct automorphism and hence a distinct algebra map from the representing Hopf algebra to the field. " +
                "An isomorphism would pull all 120 maps back to distinct characters of the tight algebra. Pairing a " +
                "character with its composite with the involution gives an equivariant map to the two-coordinate " +
                "algebra with swap. Its values on the five basis images determine the character by tight universality. " +
                "Those paired values are idempotents and have zero mixed products in both orders. Left multiplication " +
                "by a nonzero value isolates its coefficient in any linear relation. Independence bounds the support " +
                "by two. Counting tuples with zero, one or two nonzero entries gives 1 + 5 × 3 + 10 × 9 = 106. The contradiction holds for every coefficient quadruple " +
                "regardless of faithfulness of the tight map.", [Survey, Representations],
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kmv-q38-tight-p-algebra-hopf"), ResolutionKind.Refuted)))));

    private static DocumentBlock Definition(string name, string heading, Formula formula, string narrative,
        LibraryNoteRef source, params Formula[] typing) =>
        Node(name, heading, DescribeRole.Definition, StatementSource.FromAuthor(Disp(formula)),
            narrative, [source], typing);

    private static DocumentBlock Node(string name, string heading, DescribeRole role, StatementSource statement,
        string narrative, LibraryNoteRef[] sources, params Formula[] typing) =>
        Node(name, heading, role, statement, narrative, sources, null, typing);

    private static DocumentBlock Node(string name, string heading, DescribeRole role, StatementSource statement,
        string narrative, LibraryNoteRef[] sources, OpenProblemResolutionClaim? resolution,
        params Formula[] typing) => Describe.Lean(
            DescribeId.Create(name.ToLowerInvariant()), DeclarationHandle.Create(Module + "." + name), H(heading),
            statement, AssessedProvenance.FromRepo(sources),
            Blocks([Paragraph(DefinitionDsl.Text(narrative)),
                .. typing.Select(formula => new DocumentBlock.DisplayFormula(Disp(formula)))]), role,
            openProblemResolutionClaim: resolution);

    private static Formula X(string name) => F.Id(name);
    private static Formula N(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Qualified(string owner, string member) => Seq(N(owner), Dot, N(member));
    private static Formula Apply(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Fn(string name, params Formula[] args) => Apply(N(name), args);
    private static Formula P(Formula formula) => Seq(Open, formula, Close);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula And(Formula a, Formula b) => Seq(P(a), Sp, Land, Sp, P(b));
    private static Formula Imp(Formula a, Formula b) => Seq(P(a), Sp, Implies, Sp, P(b));
    private static Formula Judgment(Formula a, Formula b) => Seq(a, Colon, Sp, b);
    private static Formula Binder(Formula v, Formula type) => P(Judgment(v, type));
    private static Formula InstanceBinder(Formula type) => Seq(OpenBracket, type, CloseBracket);
    private static Formula All(Formula v, Formula type, Formula body) => ForAll([Binder(v, type)], body);
    private static Formula Some(Formula v, Formula type, Formula body) => Seq(Exists, Sp, Binder(v, type), Comma, Sp, body);
    private static Formula ForAll(Formula[] binders, Formula body) =>
        Seq([Forall, .. binders.SelectMany(binder => new[] { Sp, binder }), Comma, Sp, body]);
    private static Formula FunctionType(Formula[] binders, Formula body) =>
        Seq([.. binders.SelectMany(binder => new[] { binder, Sp, To, Sp }), body]);
    private static Formula Type => Seq(N("Type"), Sp, D(0));
    private static Formula TargetType => Seq(N("Type"), Sp, X("u"));
    private static Formula K => X("K");
    private static Formula A => X("A");
    private static Formula B => X("B");
    private static Formula C => X("C");
    private static Formula Hopf => X("H");
    private static Formula R => X("R");
    private static Formula S => X("S");
    private static Formula Tight => X("T");
    private static Formula Factor => X("f");
    private static Formula G => X("g");
    private static Formula Element => X("x");
    private static Formula Y => X("y");
    private static Formula LeftFactor => X("a");
    private static Formula RightFactor => X("b");
    private static Formula CoefficientsVariable => X("p");
    private static Formula SourceInvolution => X("s");
    private static Formula TargetInvolution => X("t");
    private static Formula Representation => X("representation");
    private static Formula Coefficients => Seq(Fn("Fin", D(4)), Sp, To, Sp, K);
    private static Formula Nonunital(Formula a, Formula b, Formula? scalars = null) =>
        Fn("NonUnitalAlgHom", scalars ?? K, a, b);
    private static Formula Linear(Formula a, Formula b) => Fn("LinearMap", K, a, b);
    private static Formula Inv(Formula b) => Fn("Involution", K, b);
    private static Formula Hom(Formula s) => Seq(s, Dot, N("hom"));
    private static Formula InvolutionHom() => Hom(SourceInvolution);
    private static Formula Mul(Formula x, Formula y) => Seq(x, Sp, Cdot, Sp, y);
    private static Formula Scale(byte i, Formula value) => Seq(Apply(CoefficientsVariable, D(i)), Sp, Cdot, Sp, P(value));
    private static Formula Injective(Formula f) => Fn("Injective", f);
    private static Formula Bijective(Formula f) => Fn("Bijective", f);
    private static Formula Represents(Formula t, Formula r) => Fn("RepresentsProduct", CoefficientsVariable, t, r);

    private static Formula[] InvolutionBinders() =>
        [Binder(K, Type), Binder(B, TargetType), InstanceBinder(Fn("Field", K)),
            InstanceBinder(Fn("NonUnitalCommRing", B)), InstanceBinder(Fn("Module", K, B)),
            Binder(SourceInvolution, Inv(B))];

    private static Formula InvolutionHomType() =>
        Judgment(Qualified("Involution", "hom"), FunctionType(InvolutionBinders(), Nonunital(B, B)));

    private static Formula InvolutionLaw() =>
        ForAll([.. InvolutionBinders(), Binder(Element, B)],
            Eq(Apply(InvolutionHom(), Apply(InvolutionHom(), Element)), Element));

    private static Formula ProductFormula()
    {
        var sx = Apply(InvolutionHom(), Element);
        var sy = Apply(InvolutionHom(), Y);
        return ForAll([
            Binder(K, Type), InstanceBinder(Fn("Field", K)),
            Binder(B, TargetType), InstanceBinder(Fn("NonUnitalCommRing", B)), InstanceBinder(Fn("Module", K, B)),
            Binder(CoefficientsVariable, Coefficients), Binder(SourceInvolution, Inv(B)),
            Binder(Element, B), Binder(Y, B)],
            Eq(Fn("pProduct", CoefficientsVariable, SourceInvolution, Element, Y),
            Seq(Scale(0, Mul(Element, Y)), Sp, Plus, Sp, Scale(1, Mul(Element, sy)), Sp, Plus, Sp,
                Scale(2, Mul(sx, Y)), Sp, Plus, Sp, Scale(3, Mul(sx, sy)))));
    }

    private static Formula[] SourceBinders() =>
        [Binder(K, Type), InstanceBinder(Fn("Field", K)), Binder(A, Type),
            InstanceBinder(Fn("NonUnitalNonAssocRing", A)), InstanceBinder(Fn("Module", K, A))];

    private static Formula[] ProductBinders(Formula targetType) =>
        [.. SourceBinders(), Binder(B, targetType),
            InstanceBinder(Fn("NonUnitalCommRing", B)), InstanceBinder(Fn("Module", K, B))];

    private static Formula RepresentationFormula() =>
        ForAll([.. ProductBinders(TargetType), Binder(CoefficientsVariable, Coefficients),
                Binder(SourceInvolution, Inv(B)), Binder(Rho, Linear(A, B))],
            Eq(Represents(SourceInvolution, Rho), P(All(LeftFactor, A, All(RightFactor, A,
                Eq(Apply(Rho, Mul(LeftFactor, RightFactor)),
                    Fn("pProduct", CoefficientsVariable, SourceInvolution, Apply(Rho, LeftFactor), Apply(Rho, RightFactor))))))));

    private static Formula[] ScalarBinders(Formula v) =>
        [InstanceBinder(Fn("IsScalarTower", K, v, v)), InstanceBinder(Fn("SMulCommClass", K, v, v))];

    private static Formula ExistsTarget(Formula v, Formula body) =>
        Some(v, Type,
            Some(new Formula.Subscript(X("ring"), v), Fn("NonUnitalCommRing", v),
            Some(new Formula.Subscript(X("module"), v), Fn("Module", K, v),
            Some(new Formula.Subscript(X("tower"), v), Fn("IsScalarTower", K, v, v),
            Some(new Formula.Subscript(X("commute"), v), Fn("SMulCommClass", K, v, v), body)))));

    private static Formula TightFormula()
    {
        var factor = And(All(Element, B, Eq(Apply(Factor, Apply(Hom(SourceInvolution), Element)), Apply(Hom(TargetInvolution), Apply(Factor, Element)))),
            All(LeftFactor, A, Eq(Apply(Factor, Apply(Rho, LeftFactor)), Apply(Sigma, LeftFactor))));
        var unique = Seq(Exists, Bang, Sp, P(Judgment(Factor, Nonunital(B, C))), Comma, Sp, factor);
        var targets = ForAll([Binder(C, Type), InstanceBinder(Fn("NonUnitalCommRing", C)),
            InstanceBinder(Fn("Module", K, C)), .. ScalarBinders(C),
            Binder(TargetInvolution, Inv(C)), Binder(Sigma, Linear(A, C))],
            Imp(Represents(TargetInvolution, Sigma), unique));
        return ForAll([.. ProductBinders(Type), .. ScalarBinders(B), Binder(CoefficientsVariable, Coefficients),
                Binder(SourceInvolution, Inv(B)), Binder(Rho, Linear(A, B))],
            Eq(Fn("IsTight", CoefficientsVariable, SourceInvolution, Rho), P(And(Represents(SourceInvolution, Rho), targets))));
    }

    private static Formula[] SourceAlgebraBinders() =>
        [Binder(K, Type), Binder(A, Type), InstanceBinder(Fn("Field", K)),
            InstanceBinder(Fn("NonUnitalNonAssocRing", A)), InstanceBinder(Fn("Module", K, A))];

    private static Formula FaithfulFormula() =>
        ForAll(SourceAlgebraBinders(), Eq(Fn("AdmitsFaithfulRepresentation", K, A),
            P(Some(CoefficientsVariable, Coefficients, ExistsTarget(B,
                Some(SourceInvolution, Inv(B), Some(Rho, Linear(A, B),
                    And(Represents(SourceInvolution, Rho), Injective(Rho)))))))));

    private static Formula Extension(Formula r) => Fn("TensorProduct", K, r, A);
    private static Formula AlgHom(Formula a, Formula b) => Fn("AlgHom", K, a, b);
    private static Formula Points(Formula r) => Apply(Seq(Representation, Dot, N("points")), r);
    private static Formula Underlying(Formula x) => Seq(x, Dot, N("val"));
    private static Formula Act(Formula r, Formula point, Formula arg) =>
        Apply(Underlying(Apply(Points(r), point)), arg);

    private static Formula[] HopfBinders() =>
        [Binder(K, Type), Binder(A, Type), Binder(Hopf, Type), InstanceBinder(Fn("Field", K)),
            InstanceBinder(Fn("NonUnitalNonAssocRing", A)), InstanceBinder(Fn("Module", K, A)),
            InstanceBinder(Fn("IsScalarTower", K, A, A)), InstanceBinder(Fn("SMulCommClass", K, A, A)),
            InstanceBinder(Fn("CommRing", Hopf)), InstanceBinder(Fn("HopfAlgebra", K, Hopf)),
            Binder(Representation, Fn("RepresentsAut", K, A, Hopf))];

    private static Formula[] PointBinders() =>
        [.. HopfBinders(), Binder(R, Type), InstanceBinder(Fn("CommRing", R)),
            InstanceBinder(Fn("Algebra", K, R))];

    private static Formula PointsType()
    {
        var aut = Seq(OpenBrace, Judgment(G, Nonunital(Extension(R), Extension(R), R)),
            Sp, Mid, Sp, Bijective(G), CloseBrace);
        return Judgment(Qualified("RepresentsAut", "points"),
            FunctionType(PointBinders(), Fn("Equiv", AlgHom(Hopf, R), aut)));
    }

    private static Formula MapMul()
    {
        var chi = X("chi");
        var psi = Psi;
        var toConv = Qualified("WithConv", "toConv");
        var convolution = Apply(Qualified("WithConv", "ofConv"),
            Seq(Apply(toConv, chi), Sp, Star, Sp, Apply(toConv, psi)));
        return ForAll([.. PointBinders(), Binder(chi, AlgHom(Hopf, R)), Binder(psi, AlgHom(Hopf, R)),
            Binder(Element, Extension(R))],
            Eq(Act(R, convolution, Element), Act(R, chi, Act(R, psi, Element))));
    }

    private static Formula Natural()
    {
        var chi = X("chi");
        var change = Apply(Qualified("TensorProduct", "map"),
            Apply(Qualified("AlgHom", "toLinearMap"), Factor),
            P(Judgment(Qualified("LinearMap", "id"), Linear(A, A))));
        return ForAll([.. HopfBinders(), Binder(R, Type), Binder(S, Type),
            InstanceBinder(Fn("CommRing", R)), InstanceBinder(Fn("CommRing", S)),
            InstanceBinder(Fn("Algebra", K, R)), InstanceBinder(Fn("Algebra", K, S)),
            Binder(Factor, AlgHom(R, S)), Binder(chi, AlgHom(Hopf, R)), Binder(Element, Extension(R))],
            Eq(Act(S, Apply(Qualified("AlgHom", "comp"), Factor, chi), Apply(change, Element)),
                Apply(change, Act(R, chi, Element))));
    }

    private static Formula PerfectFormula() =>
        ForAll(SourceAlgebraBinders(), Eq(Fn("IsPerfect", K, A),
            P(Eq(Fn("span", K, Seq(OpenBrace, Mul(LeftFactor, RightFactor), Sp, Mid, Sp,
                Seq(LeftFactor, Comma, RightFactor, Sp, InMacro, Sp, A), CloseBrace)), N("top")))));

    private static Formula ClaimFormula()
    {
        var i = X("i");
        var j = X("j");
        var n = X("n");
        var basis = X("b");
        var indices = Fn("Fin", n);
        var ei = Apply(basis, i);
        var ej = Apply(basis, j);
        var mixed = All(i, indices, All(j, indices, Imp(NotEqual(i, j),
            And(Eq(Mul(ei, ej), D(0)), Eq(Mul(ej, ei), D(0))))));
        var comparison = Some(Factor, Nonunital(Tight, Hopf), Bijective(Factor));
        var tight = Some(CoefficientsVariable, Coefficients, ExistsTarget(Tight,
            Some(SourceInvolution, Inv(Tight), Some(Rho, Linear(A, Tight),
                And(Fn("IsTight", CoefficientsVariable, SourceInvolution, Rho), And(Injective(Rho), comparison))))));
        var hopf = Some(Hopf, Type, Some(X("ring"), Fn("CommRing", Hopf),
            Some(X("hopf"), Fn("HopfAlgebra", K, Hopf), Some(Representation, Fn("RepresentsAut", K, A, Hopf), tight))));
        return ForAll([.. SourceAlgebraBinders(), .. ScalarBinders(A),
            Binder(n, Seq(Mathbb, Grp(X("N")))), Binder(basis, Fn("Basis", indices, K, A))],
            Imp(mixed, Imp(Fn("IsPerfect", K, A), Imp(Fn("AdmitsFaithfulRepresentation", K, A), hopf))));
    }
}

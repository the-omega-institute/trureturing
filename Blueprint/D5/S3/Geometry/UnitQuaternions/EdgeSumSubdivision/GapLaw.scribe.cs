using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision;

internal sealed class GapLawDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "If every edge of squared length greater than two is a cone edge, then the norm product minus the inner "
            + "product of two vertices of an iterated edge-sum child is at most one, with equality exactly for "
            + "equal norms and squared distance two.",
        H("The gap law for edge-sum subdivision"),
        Blocks(
            Paragraph(Text("A labelled tuple of vectors is divided into one central child and one corner child "
                    + "for each label. For three vectors on a plane that misses the origin, the rays of "
                    + "the children meet the plane in the vertices and the edge midpoints of a triangle, "
                    + "so the first step gives the four triangles of its edgewise subdivision, see H. "
                    + "Edelsbrunner and D. R. Grayson, Edgewise subdivision of a simplex, Discrete and "
                    + "Computational Geometry 24 (2000), 707–719, https://doi.org/10.1007/s004540010063. "
                    + "The vertices of a corner child no longer lie on a common plane parallel to the "
                    + "first one, so the later steps divide the edges at other points. The vectors "
                    + "can become arbitrarily long. The theorems below bound the difference between the "
                    + "product of the norms and the inner product of two vertices of a face, uniformly "
                    + "over all iterates. The examples that show why a hypothesis is needed are "
                    + "computed by hand and are not part of the formal proofs.")),
            Paragraph(Text("For two labels and the standard basis of the plane, the vertices of the faces are "
                    + "the neighbours in the Stern–Brocot tree, and the bound is contained in the "
                    + "classical identity (a²+b²)(c²+d²) = (ac+bd)² + (ad−bc)² with ad − bc = ±1.")),
            Describe.Lean(
                DescribeId.Create("tuple-children"),
                DeclarationHandle.Create(Module + "child"),
                H("Children of a labelled tuple"),
                StatementSource.FromAuthor(Disp(ChildFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let S be the sum of the tuple. The central child has the vectors S − v(i). The "
                        + "corner child with the letter j keeps the vector v(j) and adds it to every other "
                        + "vector of the tuple. For a triple (a,b,c) the central child consists of b+c, c+a "
                        + "and a+b, and the corner child with the letter of a is (a, a+b, a+c). A tuple with "
                        + "n labels has n+1 children."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("tuple-faces"),
                DeclarationHandle.Create(Module + "face"),
                H("Iterated children"),
                StatementSource.FromAuthor(Disp(FaceFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("An address is a finite word whose letters are none, for the central child, and "
                        + "some j, for the corner child with the label j. The letters are applied from left "
                        + "to right. The labels of the tuple are carried along, so the vertex with label i of "
                        + "the face at the address w is face(v,w,i)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("edge-cone"),
                DeclarationHandle.Create(Module + "forwardCone"),
                H("The cone of a difference vector"),
                StatementSource.FromAuthor(Disp(ConeFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The cone of d consists of the vectors y whose inner product with d is at least the "
                        + "square root of max(0,|d|²−2) times |y|. For |d|² at most two it is the half-space "
                        + "of vectors with nonnegative inner product with d. By the triangle inequality the "
                        + "cone is closed under addition."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cone-edge"),
                DeclarationHandle.Create(Module + "ConeEdge"),
                H("Cone edges"),
                StatementSource.FromAuthor(Disp(ConeEdgeFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The edge between the labels i and j is a cone edge if the whole tuple lies in the "
                        + "cone of v(i) − v(j) or in the cone of v(j) − v(i)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mirror-edge"),
                DeclarationHandle.Create(Module + "MirrorEdge"),
                H("Mirror edges"),
                StatementSource.FromAuthor(Disp(MirrorEdgeFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The edge between i and j is a mirror edge if the orthogonal reflection in the "
                        + "difference d = v(i) − v(j) exchanges the two vectors and fixes the rest of the "
                        + "tuple, and if |d|² = 2."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("tame-tuple"),
                DeclarationHandle.Create(Module + "Tame"),
                H("Tame tuples"),
                StatementSource.FromAuthor(Disp(TameFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A tuple is tame if all its inner products are nonnegative and each of its edges is "
                        + "a mirror edge or a cone edge."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("weakly-tame-tuple"),
                DeclarationHandle.Create(Module + "WeaklyTame"),
                H("Weakly tame tuples"),
                StatementSource.FromAuthor(Disp(WeaklyTameFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Here only the edges of squared length greater than two are restricted, and they have "
                        + "to be cone edges. The signs of the inner products are not restricted. A mirror edge "
                        + "has squared length two, so every tame tuple is weakly tame."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("weakly-tame-gap-law"),
                DeclarationHandle.Create(Module + "weaklyTame_gap"),
                H("The gap law"),
                StatementSource.FromAuthor(Disp(WeakGapFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Here p and q are the vectors with the labels i and j in the face at the address w. "
                        + "The gap |p||q| − ⟨p,q⟩ is at most one on every edge of every face, and it equals one "
                        + "exactly for equal norms and squared edge length two. It is never negative by the "
                        + "Cauchy–Schwarz inequality, and it is positive if the root is linearly independent "
                        + "and the labels are different.")),
                    Paragraph(Text("The condition on the long edges cannot be dropped. The orthogonal vectors 2e₁ and "
                        + "2e₂ have the gap 4. Their difference has the squared length 8 and the inner product "
                        + "4 with 2e₁, which is less than 2√6, so their edge is not a cone edge. Linear "
                        + "independence is needed for the positive lower bound. If |a| = 1, the tuple (a, 2a) "
                        + "has only one edge, of squared length one, so it is weakly tame, and its gap is zero.")),
                    Paragraph(Text("The proof shows that every child of a weakly tame tuple is weakly tame. The central "
                        + "child and the corner children with a letter other than i and j change the difference "
                        + "v(i) − v(j) at most by a sign. The cone of this difference is closed under addition, "
                        + "and every vector of a child is a sum of vectors of the parent, so the cone condition "
                        + "is inherited. The corner child with the letter j has the difference v(i) at the edge "
                        + "between i and j. If |v(i)|² > 2, it therefore has to be shown that every vector v(k) "
                        + "of the tuple lies in the cone of v(i).")),
                    Paragraph(Text("First, ⟨v(i),v(k)⟩ is nonnegative. For |v(i) − v(k)|² ≤ 2 this follows from "
                        + "2⟨v(i),v(k)⟩ = |v(i)|² + |v(k)|² − |v(i) − v(k)|². Otherwise the edge between i and "
                        + "k is a cone edge, and the cone condition for v(k) or for v(i) shows that ⟨v(i),v(k)⟩ "
                        + "is at least |v(k)|² or at least |v(i)|². What remains is an inequality for the Gram "
                        + "determinant of v(i) and v(k). This determinant does not change if v(i) is replaced "
                        + "by v(i) − v(k), and the inequality follows from the cone condition for this "
                        + "difference.")),
                    Paragraph(Text("The identity 2(|p||q| − ⟨p,q⟩) = |p−q|² − (|p|−|q|)² gives the bound and the case of "
                        + "equality for |p−q|² ≤ 2. For a longer edge, one of the two vectors, say q, lies in "
                        + "the cone of p − q. With r = √(|p−q|²−2) this means ⟨p,q⟩ ≥ (|q| + r)|q|. If the gap "
                        + "were at least one, then |p||q| would be greater than (|q| + r)|q|, so that |p| > |q| "
                        + "+ r, and the same identity would give a gap smaller than one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weakly-tame-square-law"),
                DeclarationHandle.Create(Module + "weaklyTame_square_law"),
                H("The square law for integral tuples"),
                StatementSource.FromAuthor(Disp(SquareLawFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("If the inner products of the root tuple are integers, then so are those of every "
                        + "face. Let the product |p|²|q|² be the square of an integer z. Then |p||q| = |z|, and "
                        + "the gap |z| − ⟨p,q⟩ is an integer in the interval (0,1], so it equals one. The gap "
                        + "law gives equal norms and squared edge length two. Conversely, for equal norms the "
                        + "product is the square of the integer |p|², so the gap equals one again and |p||q| = "
                        + "⟨p,q⟩ + 1.")),
                    Paragraph(Text("Each hypothesis is needed. The tuple (a, 2a) with |a| = 1 is weakly tame with "
                        + "integral inner products, but it is linearly dependent, and the product of the "
                        + "squared norms is 4 although the norms are different. The orthogonal vectors e₁ and "
                        + "2e₂ have the same product and different norms. They are linearly independent with "
                        + "integral inner products, but their edge has the squared length 5 and is not a cone "
                        + "edge. Two vectors with the squared norms 2 and 1/2 at an angle of 60 degrees are "
                        + "linearly independent. Their squared distance is 3/2, so they are weakly tame, and "
                        + "the product of the squared norms is 1. Here the inner product 1/2 is not an integer."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tame-gap-law"),
                DeclarationHandle.Create(Module + "tame_gap"),
                H("The gap law for tame tuples"),
                StatementSource.FromAuthor(Disp(TameGapFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a tame root the address decides which edges have gap one. An edge of the root "
                        + "with equal norms is a mirror edge, because a cone edge has different norms. It stays "
                        + "a mirror edge in every child whose letter is not one of its two labels. A central "
                        + "letter reverses the difference of the two vectors, and a corner letter does not "
                        + "change it, so the sign of the difference is determined by the parity of the number "
                        + "count(none,w) of central letters in the address. A corner letter that belongs to the "
                        + "edge turns it into a cone edge, and a cone edge stays a cone edge in all further "
                        + "children. Cone edges have different norms and a gap smaller than one.")),
                    Paragraph(Text("The sign condition in the definition of a tame tuple is needed here. The vectors "
                        + "(1/√2, 1/√6) and (−1/√2, 1/√6) form a mirror edge, and their inner product is −1/3. "
                        + "The corner child with the letter of the first vector consists of this vector and the "
                        + "sum (0, 2/√6). Both have the squared norm 2/3, although a label of the edge occurs "
                        + "in the address.")),
                    Paragraph(Text("The condition on the short edges cannot be dropped either. All edges of the triple "
                        + "e₁, e₂ and c = (3/5, 3/10, 1/10) have squared length at most two, and e₁ and e₂ have "
                        + "equal norms. The corner child with the letter of c contains e₁ + c and e₂ + c, whose "
                        + "norms are different. Linear independence is needed because the tuple (a, 2a) with "
                        + "|a| = 1 is tame and has gap zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("form-roots-tame"),
                DeclarationHandle.Create(Module + "formRoot_tame"),
                H("A family of tame roots"),
                StatementSource.FromAuthor(Disp(FormRootFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For finitely many labels, the numbers on the right are the Gram matrix of the "
                        + "standard basis for the quadratic form ∑ x(i)² + t(∑ x(i))². All vectors have the "
                        + "squared norm 1 + t, their differences have the squared length two, and v(i) − v(j) "
                        + "is orthogonal to every other vector of the tuple. So every edge is a mirror edge. "
                        + "Linear independence follows by pairing a finite linear relation with each of its "
                        + "vectors and adding the results.")),
                    Paragraph(Text("The condition t ≥ 0 is needed as soon as there are two labels. The inner product of "
                        + "two different vectors is t, and in a tame tuple it is not negative."))),
                DescribeRole.Theorem))));

    private static Formula Tuples(Formula group) => Seq(
        GivenTwo("I", "E", Type), group, Given("v", Arrow(I, E)));

    private static Formula Finite => Seq(Instance(Fn("Fintype", I)), Instance(Fn("DecidableEq", I)));

    private static Formula Euclidean => Seq(
        Instance(Fn("NormedAddCommGroup", E)), Instance(Fn("InnerProductSpace", Reals, E)));

    private static Formula Child(Formula letter, Formula label) => Fn("child", V, letter, label);

    private static Formula ChildFormula() => new Formula.Aligned([
        Seq(GivenTwo("I", "M", Type), Finite, Instance(Fn("AddCommGroup", M)),
            Given("v", Arrow(I, M)), GivenTwo("i", "j", I)),
        And(Equal(Child(Constant("none"), Label), Subtract(Par(Total), Vec(Label))),
            And(Equal(Child(Fn("some", Other), Other), Vec(Other)),
                Imp(NotEqual(Label, Other),
                    Equal(Child(Fn("some", Other), Label), Add(Vec(Label), Vec(Other))))))]);

    private static Formula Total => Seq(new Formula.Subscript(Sum, Seq(K, InMacro, Sp, I)), Sp, Vec(K));

    private static Formula FaceFormula() => new Formula.Aligned([
        Seq(GivenTwo("I", "M", Type), Finite, Instance(Fn("AddCommGroup", M)),
            Given("v", Arrow(I, M)), Given("a", Fn("Option", I)), Given("w", Words)),
        And(Equal(Fn("face", V, Seq(OpenBracket, CloseBracket)), V),
            Equal(Fn("face", V, Seq(Letter, Colon, Colon, W)), Fn("face", Fn("child", V, Letter), W)))]);

    private static Formula ConeFormula() => new Formula.Aligned([
        Seq(Given("E", Type), Euclidean, GivenTwo("d", "y", E)),
        Equivalent(Member(Y, Fn("forwardCone", Diff)),
            AtMost(Multiply(Root(Fn("max", Num(0), Subtract(Square(Length(Diff)), Num(2)))), Length(Y)),
                Inner(Diff, Y)))]);

    private static Formula InCone(Formula difference) =>
        All("k", I, Member(Vec(K), Fn("forwardCone", difference)));

    private static Formula ConeEdgeFormula() => new Formula.Aligned([
        Seq(Tuples(Euclidean), GivenTwo("i", "j", I)),
        Equivalent(Fn("ConeEdge", V, Label, Other),
            Or(InCone(Subtract(Vec(Label), Vec(Other))), InCone(Subtract(Vec(Other), Vec(Label)))))]);

    private static Formula MirrorEdgeFormula() => new Formula.Aligned([
        Seq(Tuples(Euclidean), GivenTwo("i", "j", I)),
        Equivalent(Fn("MirrorEdge", V, Label, Other),
            And(Equal(Square(Length(Subtract(Vec(Label), Vec(Other)))), Num(2)),
                And(Equal(Length(Vec(Label)), Length(Vec(Other))),
                    All("k", I, Imp(NotEqual(K, Label), Imp(NotEqual(K, Other),
                        Equal(Inner(Subtract(Vec(Label), Vec(Other)), Vec(K)), Num(0))))))))]);

    private static Formula Nonnegative => All("i", I, All("j", I,
        AtMost(Num(0), Inner(Vec(Label), Vec(Other)))));

    private static Formula TameFormula() => new Formula.Aligned([
        Tuples(Euclidean),
        Equivalent(Fn("Tame", V), And(Nonnegative,
            All("i", I, All("j", I, Imp(NotEqual(Label, Other),
                Or(Fn("MirrorEdge", V, Label, Other), Fn("ConeEdge", V, Label, Other)))))))]);

    private static Formula WeaklyTameFormula() => new Formula.Aligned([
        Tuples(Euclidean),
        Equivalent(Fn("WeaklyTame", V),
            All("i", I, All("j", I,
                Imp(Less(Num(2), Square(Length(Subtract(Vec(Label), Vec(Other))))),
                    Fn("ConeEdge", V, Label, Other)))))]);

    private static Formula Gap => Subtract(Multiply(Length(P), Length(Q)), Inner(P, Q));

    private static Formula Edge => Seq(Let("p", Fn("face", V, W, Label)), Comma, Sp,
        Let("q", Fn("face", V, W, Other)), Semi);

    private static Formula Addresses => Seq(Given("w", Words), GivenTwo("i", "j", I),
        NotEqual(Label, Other), Sp, Implies);

    private static Formula Independent => Fn("LinearIndependent", Reals, V);

    private static Formula WeakGapFormula() => new Formula.Aligned([
        Tuples(Seq(Finite, Euclidean)),
        Seq(Fn("WeaklyTame", V), Sp, Implies),
        Seq(Given("w", Words), GivenTwo("i", "j", I)),
        Edge,
        Seq(AtMost(Gap, Num(1)), Sp, Land),
        Seq(Par(Equivalent(Equal(Gap, Num(1)),
            And(Equal(Length(P), Length(Q)), Equal(Square(Length(Subtract(P, Q))), Num(2))))), Sp, Land),
        Par(Imp(Independent, Imp(NotEqual(Label, Other), Less(Num(0), Gap))))]);

    private static Formula NormProduct => Multiply(Square(Length(P)), Square(Length(Q)));

    private static Formula SquareLawFormula() => new Formula.Aligned([
        Tuples(Seq(Finite, Euclidean)),
        Seq(Independent, Sp, Implies, Sp, Fn("WeaklyTame", V), Sp, Implies),
        Seq(Par(All("i", I, All("j", I, Some("z", Integers,
            Equal(Inner(Vec(Label), Vec(Other)), F.Id("z")))))), Sp, Implies),
        Addresses,
        Edge,
        Seq(Par(Equivalent(Par(Some("z", Integers, Equal(NormProduct, Square(F.Id("z"))))),
            Equal(Length(P), Length(Q)))), Sp, Land),
        Par(Imp(Equal(Length(P), Length(Q)),
            And(Equal(Square(Length(Subtract(P, Q))), Num(2)),
                Equal(NormProduct, Square(Add(Inner(P, Q), Num(1)))))))]);

    private static Formula Persistent => And(Equal(Length(Vec(Label)), Length(Vec(Other))),
        And(Absent(Label), Absent(Other)));

    private static Formula CentralSign => new Formula.Power(
        Par(new Formula.Negate(Num(1))), Fn("count", Constant("none"), W));

    private static Formula TameGapFormula() => new Formula.Aligned([
        Tuples(Seq(Finite, Euclidean)),
        Seq(Independent, Sp, Implies, Sp, Fn("Tame", V), Sp, Implies),
        Addresses,
        Edge,
        Seq(Open, Persistent, Sp, Implies),
        Seq(Equal(Length(P), Length(Q)), Sp, Land, Sp,
            Equal(Subtract(P, Q), Multiply(CentralSign, Par(Subtract(Vec(Label), Vec(Other))))),
            Sp, Land, Sp, Equal(Gap, Num(1)), Close, Sp, Land),
        Seq(Open, new Formula.Not(Persistent), Sp, Implies),
        Seq(NotEqual(Length(P), Length(Q)), Sp, Land, Sp, Less(Num(0), Gap), Sp, Land, Sp,
            Less(Gap, Num(1)), Close)]);

    private static Formula FormRootFormula() => new Formula.Aligned([
        Seq(GivenTwo("I", "E", Type), Instance(Fn("DecidableEq", I)), Euclidean,
            Given("v", Arrow(I, E)), Given("t", Reals)),
        Seq(AtMost(Num(0), Param), Sp, Implies),
        Seq(Par(All("i", I, All("j", I, Equal(Inner(Vec(Label), Vec(Other)),
            Add(Delta(Label, Other), Param))))), Sp, Implies),
        And(Independent, Fn("Tame", V))]);

    private static Formula Vec(Formula label) => new Formula.Apply(V, [label]);
    private static Formula Words => Fn("List", Fn("Option", I));
    private static Formula I => F.Id("I");
    private static Formula E => F.Id("E");
    private static Formula M => F.Id("M");
    private static Formula V => F.Id("v");
    private static Formula W => F.Id("w");
    private static Formula P => F.Id("p");
    private static Formula Q => F.Id("q");
    private static Formula K => F.Id("k");
    private static Formula Y => F.Id("y");
    private static Formula Diff => F.Id("d");
    private static Formula Label => F.Id("i");
    private static Formula Other => F.Id("j");
    private static Formula Letter => F.Id("a");
    private static Formula Param => F.Id("t");

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Type => Seq(Operatorname, Grp(F.Id("Type")));

    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);

    private static Formula Let(string name, Formula value) =>
        Seq(Operatorname, Grp(F.Id("let")), Sp, F.Id(name), Colon, Eq, Sp, value);

    private static Formula Given(string names, Formula type) =>
        Seq(Forall, Sp, F.Id(names), Colon, Sp, type, Comma, Sp);

    private static Formula GivenTwo(string first, string second, Formula type) =>
        Seq(Forall, Sp, F.Id(first), Comma, Sp, F.Id(second), Colon, Sp, type, Comma, Sp);

    private static Formula Instance(Formula content) => Seq(OpenBracket, content, CloseBracket, Sp);

    private static Formula Arrow(Formula source, Formula target) => new Formula.TypeArrow(source, target);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Or(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Or, right);

    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);

    private static Formula Equivalent(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);

    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);

    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Member(Formula element, Formula set) =>
        new Formula.Relation(element, FormulaRelationOperator.MemberOf, set);

    private static Formula Length(Formula vector) => new Formula.Norm(vector);

    private static Formula Square(Formula value) => new Formula.Power(value, Num(2));

    private static Formula Inner(Formula left, Formula right) =>
        Seq(Langle, Sp, left, Comma, Sp, right, Rangle);

    private static Formula Root(Formula radicand) => Seq(Sqrt, Grp(radicand));

    private static Formula Constant(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Delta(Formula left, Formula right) => Seq(Open,
        Operatorname, Grp(F.Id("if")), Sp, Equal(left, right), Sp,
        Operatorname, Grp(F.Id("then")), Sp, Num(1), Sp,
        Operatorname, Grp(F.Id("else")), Sp, Num(0), Close);

    private static Formula Par(Formula content) => Seq(Open, content, Close);

    private static Formula Absent(Formula label) =>
        new Formula.Not(new Formula.Relation(Fn("some", label), FormulaRelationOperator.MemberOf, W));
}

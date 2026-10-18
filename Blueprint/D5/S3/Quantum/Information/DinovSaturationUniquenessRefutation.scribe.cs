using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information;

internal sealed class DinovSaturationUniquenessRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Information/DinovSaturationUniquenessRefutation.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/QuantumStates/dinov2026kime");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two fourth-harmonic Cartesian states have the same full factored action law, identity covariance, and uncertainty one in each degree, yet their state laws differ.",
        H("Fourth-harmonic Cartesian laws"), Blocks(
            Paragraph(Text("CartesianTwo is the product of two real coordinate pairs. In each pair x=(q,p), R2(x)=q^2+p^2. cartesianLaw is product Lebesgue volume weighted by ofReal of the real density. All equalities of laws are equalities of measures and therefore ignore changes on null sets. The angular reference has total mass 2*pi, rather than one.")),
            Node("fourthPolynomial", "The fourth-harmonic numerator", All("x", PairType,
                Eq(Call("fourthPolynomial", V("x")), Add(Sub(Pow(Snd(V("x")), D(4)),
                    Mul(D(6), Mul(Pow(Snd(V("x")), D(2)), Pow(Fst(V("x")), D(2))))), Pow(Fst(V("x")), D(4))))),
                "The quotient fourthPolynomial(x)/R2(x)^2 is the fourth harmonic on a positive-radius circle."),
            Node("phase4", "Angular density", All("t", R, Eq(Call("phase4", V("t")),
                Div(Add(D(1), Div(Call("cos", Mul(D(4), V("t"))), D(2))), Mul(D(2), V("pi"))))),
                "The harmonic amplitude is one half. The denominator uses the unnormalized angular volume."),
            Node("fourthOne", "One-pair Cartesian density", All("x", PairType, Eq(Call("fourthOne", V("x")),
                Call("ite", Lt(D(0), Radius(V("x"))),
                    Mul(Call("uniformOne", V("x")), Add(D(1), Div(Call("fourthPolynomial", V("x")),
                        Mul(D(2), Pow(Radius(V("x")), D(2)))))), D(0))))),
                "The value at zero radius is zero. No continuity at the origin is asserted. The rational expression is continuous on strictly positive radii."),
            Node("uniformOne", "One-pair radial comparator", All("x", PairType,
                Eq(Call("uniformOne", V("x")), Div(Call("exp", new Formula.Negate(Div(Radius(V("x")), D(2)))), Mul(D(2), V("pi"))))),
                "The Gaussian comparator keeps its positive Gaussian value at the origin."),
            Node("F4", "Two-pair fourth-harmonic density", All("x", V("CartesianTwo"),
                Eq(Call("Ffour", V("x")), Mul(Call("fourthOne", Fst(V("x"))), Call("fourthOne", Snd(V("x")))))),
                "Ffour denotes the Lean declaration F4. The two coordinate-pair densities multiply."),
            Node("G", "Two-pair uniform comparator", All("x", V("CartesianTwo"),
                Eq(Call("G", V("x")), Mul(Call("uniformOne", Fst(V("x"))), Call("uniformOne", Snd(V("x")))))),
                "The result proves Borel measurability, nonnegativity, unit mass and finite entropy for both Cartesian densities."),
            Node("r0", "The full joint action density", All("J", PairType, Eq(Call("rzero", V("J")),
                Call("exp", new Formula.Negate(Add(Fst(V("J")), Snd(V("J"))))))),
                "rzero denotes r0. Its intended reference is the product of Lebesgue measures restricted to strictly positive actions."),
            Node("omega", "The source symplectic form", All("i", IndexType, All("k", IndexType,
                Eq(Call("omega", V("i"), V("k")), Call("ite", Eq(Fst(V("i")), Fst(V("k"))),
                    Call("ite", Snd(V("i")), Call("ite", Snd(V("k")), D(0), new Formula.Negate(D(1))),
                        Call("ite", Snd(V("k")), D(1), D(0))), D(0)))))),
                "The first Bool selects the degree of freedom. The second selects q for false and p for true. Each diagonal two by two block is [[0,1],[-1,0]]."),
            Node("frequencyOne", "A frequency-one Williamson certificate", All("Sigma", MatrixType,
                Iff(Call("frequencyOne", V("Sigma")), And(Lt(D(0), D(1)), Exists("S", MatrixType,
                    And(Eq(Mul(Mul(V("S"), V("omega")), Call("transpose", V("S"))), V("omega")),
                        Eq(Mul(Mul(V("S"), V("Sigma")), Call("transpose", V("S"))), D(1))))))),
                "This uses the source convention S*omega*S.transpose=omega and S*Sigma*S.transpose=I. It specifies positive frequency one; it does not assert a general Williamson theorem."),
            Node("claim", "The necessary saturation-uniqueness specialization", ClaimFormula(),
                "This is the n=2, s=0, factored-exponential-action specialization of Conjecture 3.22(iii), with every state, action, entropy, covariance, Williamson, and saturation condition explicit. The sourceState predicate requires unit Cartesian mass, entropy integrability at both reference levels and equality of those integrals, actual coordinate L2 membership, positive definite actual covariance, and the quotient-angle Cartesian pushforward. commonActionMarginal requires fiber integrability and the full joint action law at both source and Cartesian levels for both states. phaseUniformProduct requires uniform conditional phases and two normalized action factors. The conclusion is equality of the actual Cartesian laws. The result constructs every antecedent internally for Ffour and G."),
            Node("cartesian_laws_ne", "The two actual Cartesian measures differ", new Formula.Not(Eq(Law(V("Ffour")), Law(V("G")))),
                "Equality of weighted Lebesgue measures would imply equality of their nonnegative densities almost everywhere. Both densities are continuous on the open set where both radii are positive. Full support of Lebesgue volume would then give equality throughout that open set. At ((0,1),(0,1)), each fourth-harmonic factor is three halves of its radial comparator, contradicting equality. This proves a difference of measures, rather than merely unequal values at isolated angles. The result supplies all the action, entropy, covariance and saturation certificates before applying this inequality.", DescribeRole.Theorem),
            Node("result", "Saturation does not determine the Cartesian state law", new Formula.Not(V("claim")),
                "The proof transports angular volume of mass 2*pi and positive-action Lebesgue volume through the actual quotient-angle chart. A radial square substitution and the polar Jacobian give Cartesian Lebesgue volume; the angular seam and omitted axis are null. Weighted transport then proves both Cartesian probability laws. The full joint action pushforwards and the conditional phase integrals agree with rzero at source and Cartesian levels. A product logarithm decomposition proves genuine entropy integrability and equality across the chart; each density is at most one almost everywhere, giving both entropy lower bounds zero. Fourth harmonics have zero first and mixed angular moments and angular square moments one half. Together with the exponential action moment, these give coordinate L2 membership and the actual full covariance I. The identity matrix supplies a symplectic Williamson certificate in the source convention with positive frequency one, and both actual per-degree uncertainties are one. The unequal Cartesian measures contradict claim. This refutes the stated saturation-uniqueness specialization, separately from the earlier minimum-clause refutation. No smoothness at the Cartesian origin or general-spectrum characterization is asserted.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string declaration, string title, Formula formula, string prose,
        DescribeRole role = DescribeRole.Definition) => Describe.Lean(
        DescribeId.Create("dinov-saturation-" + declaration.ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(Disp(formula)),
        AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);

    private static Formula V(string s) => F.Id(s);
    private static Formula Call(string s, params Formula[] args) => new Formula.Apply(Seq(Operatorname, Grp(V(s))), [.. args]);
    private static Formula All(string s, Formula t, Formula b) => new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(s), t, b);
    private static Formula Exists(string s, Formula t, Formula b) => new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(s), t, b);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, Grp(b));
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Grp(a), FormulaLogicOperator.And, Grp(b));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Grp(a), FormulaLogicOperator.Implies, Grp(b));
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Div(Formula a, Formula b) => new Formula.Fraction(a, b);
    private static Formula Pow(Formula a, Formula b) => new Formula.Power(Grp(a), b);
    private static Formula Fst(Formula a) => Call("fst", a);
    private static Formula Snd(Formula a) => Call("snd", a);
    private static Formula Radius(Formula a) => Call("Rtwo", a);
    private static Formula Law(Formula a) => Call("cartesianLaw", a);
    private static Formula R => Seq(Mathbb, Grp(V("R")));
    private static Formula PairType => Call("Product", R, R);
    private static Formula IndexType => Call("Product", V("Bool"), V("Bool"));
    private static Formula MatrixType => Call("Matrix", IndexType, IndexType, R);

    private static Formula ClaimFormula()
    {
        var f = V("F"); var h = V("H");
        var dt = new Formula.TypeArrow(V("CartesianTwo"), R);
        Formula C(Formula a) => Call("actualCovariance", Law(a));
        Formula Saturated(Formula a) => All("j", V("Bool"), Eq(Call("sourceUncertainty", a, V("j")), D(1)));
        Formula body = Eq(Law(f), Law(h));
        Formula[] premises = [Call("actionDensity", V("rzero")), Call("sourceState", f), Call("sourceState", h),
            Call("commonActionMarginal", f, h, V("rzero")), Call("phaseUniformProduct", h, V("rzero")),
            Le(D(0), Call("sourceEntropy", f)), Le(D(0), Call("sourceEntropy", h)), Eq(C(f), D(1)), Eq(C(h), D(1)),
            Call("frequencyOne", C(f)), Call("frequencyOne", C(h)), Saturated(f), Saturated(h)];
        for (var i = premises.Length - 1; i >= 0; --i) body = Imp(premises[i], body);
        return Iff(V("claim"), All("F", dt, All("H", dt, body)));
    }
}

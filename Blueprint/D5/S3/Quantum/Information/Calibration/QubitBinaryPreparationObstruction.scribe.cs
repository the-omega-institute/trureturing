using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.Calibration;

internal sealed class QubitBinaryPreparationObstructionDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Divergence/regula2026traceunique");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Binary preparation calibration, metric laws and affine data processing do not determine trace distance on the closed qubit Bloch ball.",
        H("Two preparation labels do not determine the qubit metric"),
        Blocks(
            Paragraph(Text("Regula's Theorem 1 and equations (8)–(14) characterize trace distance with operations across finite dimensions. The result here concerns a different, fixed-carrier hypothesis: only two preparation labels and endomorphisms of the closed three-dimensional Bloch ball. It refutes uniqueness under those hypotheses and does not refute the source theorem. The carrier is the existing PiL2 EuclideanSpace over the real numbers indexed by Fin 3. No identification of all physical CPTP channels with this affine interface is part of the formal statement.")),
            Definition("Bloch", "Euclidean Bloch coordinates",
                "Bloch is EuclideanSpace over the reals indexed by Fin 3, with its Euclidean norm and real inner product. Coordinates zero and one are the first two Cartesian coordinates."),
            Definition("Ball", "The closed state ball",
                "Ball is the subtype of all Bloch vectors whose Euclidean norm is at most one. Boundary and interior points are both included."),
            Definition("BallMap", "The affine operation interface",
                "BallMap consists of ambient real affine maps T from Bloch to Bloch together with the proof that T maps every point of Ball into Ball. The family contains the identity and is closed under composition. The quantifier covers all such maps; complete positivity is not asserted or used."),
            Definition("feature", "A nonlinear scalar feature",
                "For every Bloch vector x, feature(x) = (2 minus the squared norm of x) times x(0) times x(1), divided by sqrt(3). This total polynomial divided by a positive constant is defined on the entire ambient Euclidean space."),
            Theorem("binary_feature_bound", "The analytic binary preparation bound",
                "For any a,b in the closed unit ball and any p,q in [0,1], the absolute feature gap between (1-p)a+pb and (1-q)a+qb is at most |p-q|. This is an unconditional estimate for every chord, including coincident endpoints and boundary chords."),
            Paragraph(Text("Here is the analytic certificate used in the proof. For a unit vector v, put u = norm(x) squared, A = inner(x,v), and H = (2-u)(x(0)v(1)+x(1)v(0)) minus 2A x(0)x(1). With Qx = (x(1),x(0),0), H is inner(Qx,(2-u)v-Ax). Since norm(Qx) squared is at most u, Cauchy–Schwarz gives H squared at most u((2-u) squared minus (4-3u)A squared). The squared half-chord length through x is R squared = 1-u+A squared.")),
            Paragraph(Text("For 0 <= u <= 1 and arbitrary real t, completing the square reduces (1-u+t)u((2-u) squared minus (4-3u)t) <= 3/4 to nonnegativity of P(u) = -16u^5+88u^4-185u^3+176u^2-73u+12. Its degree-five Bernstein coefficients on [0,1/2] are (12,47/10,9/5,79/80,21/20,11/8), and on [1/2,1] they are (11/8,17/10,183/80,101/40,12/5,2). Both polynomial identities and nonnegativity are proved with exact real arithmetic. Therefore R squared times (H/sqrt(3)) squared is at most 1/4.")),
            Paragraph(Text("The distance between any two endpoints on that line is at most 2R, as follows by expanding their squared norms and adding a square. Normalize a nonzero endpoint difference, combine the two inequalities, and obtain derivative norm at most one for the feature along t mapped to a+t(b-a). Coincident endpoints are handled separately. HasDerivAt.inner computes the derivative, and Mathlib's convex-set mean value theorem yields the displayed binary bound. No differentiability or chord bound is left as an assumption.")),
            Definition("act", "Affine action on the state ball",
                "act(T,x) is T applied to the ambient vector of x, paired with the ball-preservation proof. Its domain and codomain are the same Ball."),
            Definition("traceDistance", "The Bloch trace-distance expression",
                "traceDistance(x,y) is half the Euclidean norm of x-y. This is the Bloch-coordinate expression; the module does not introduce a matrix trace-norm stack."),
            Definition("mix", "Binary preparation",
                "mix(a,b,t,ht) is a+t(b-a), where ht proves t belongs to [0,1]. Convexity is proved directly from the Euclidean triangle inequality. The probability assigned to b is t."),
            Definition("counterDistance", "The explicit supremum distance",
                "counterDistance(x,y) is the supremum over T in BallMap of max(traceDistance(Tx,Ty), |feature(Tx)-feature(Ty)|). Each term is at most one, and the family is nonempty. Including the trace term inside the supremum makes the semigroup composition proof direct. This displayed formula is the formal construction used here."),
            Definition("counterMetric", "The actual metric structure",
                "counterMetric is a MetricSpace structure on Ball with distance counterDistance. The proof supplies zero diagonal, symmetry, the triangle inequality and separation. Identity-map trace domination supplies separation; the supremum of the bounded family supplies the triangle inequality."),
            Theorem("counter_binary", "Binary reverse calibration of the metric",
                "For all preparation states a,b, all p,q in [0,1], and their membership proofs, counterDistance(mix(a,b,p),mix(a,b,q)) <= |p-q|. Every affine image remains a pair of mixtures of the same two image states. Apply the analytic feature bound and the Euclidean trace-distance bound before taking the supremum."),
            Theorem("counter_data_processing", "Data processing on the fixed ball",
                "For every S in BallMap and x,y in Ball, counterDistance(Sx,Sy) <= counterDistance(x,y). Each probe after S is exactly the probe indexed by the composition T after S, which belongs to the same family."),
            Theorem("diameter_calibration", "Exact binary classical consistency",
                "For every a,b in Ball with norm(b-a)=2 and every p,q in [0,1], counterDistance(mix(a,b,p),mix(a,b,q)) = |p-q|. The Euclidean trace term equals |p-q|, and binary reverse calibration gives the other inequality. In the Bloch interpretation these are mixtures of the same antipodal pure endpoints, covering a common commuting diameter."),
            Definition("witnessLeft", "The first exact state",
                "witnessLeft has coordinates (3/4,0,0), whose squared Euclidean norm is 9/16."),
            Definition("witnessRight", "The second exact state",
                "witnessRight has coordinates (3/4,1/8,0), whose squared Euclidean norm is 37/64. Both vectors are therefore in the closed ball."),
            Theorem("strict_witness", "An exact strict gap",
                "At these two states, traceDistance = 1/16, counterDistance >= 273/(2048 sqrt(3)), and 1/16 < 273/(2048 sqrt(3)). The identity affine map attains the displayed feature gap. The strict comparison follows from sqrt(3)>0 and sqrt(3) squared = 3, with exact rational arithmetic."),
            Definition("claim", "The fixed-ball uniqueness assertion",
                "For every MetricSpace structure m on this same Ball, assume its distance dominates traceDistance, obeys binary reverse calibration, contracts under all BallMap operations and has exact diameter calibration. The assertion is that its distance then equals traceDistance at every pair of states. Every probability parameter and both endpoint states remain universally quantified."),
            Theorem("result", "The uniqueness assertion is false",
                "counterMetric satisfies every hypothesis of claim. Applying uniqueness to witnessLeft and witnessRight contradicts the exact strict gap. The theorem has no term premises. The formal scope is the fixed closed Bloch ball and its ball-preserving affine endomorphisms; no matrix-channel realization bridge, higher-dimensional uniqueness theorem or finite-process norm characterization is claimed."))));

    private static DocumentBlock Definition(string name, string title, string prose) =>
        Node(name, title, prose, DescribeRole.Definition);

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Node(name, title, prose, DescribeRole.Theorem);

    private static DocumentBlock Node(string name, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("qubit-binary-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title),
            role == DescribeRole.Theorem ? StatementSource.FromAuthor(Disp(Presentation(name)))
                : StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);

    private static Formula X(string name) => F.Id(name);
    private static Formula Real => Seq(Mathbb, Grp(X("R")));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula EqTo(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula LeTo(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Sub(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Abs(Formula a) => Seq(Bar, a, Bar);
    private static Formula Fr(Formula a, Formula b) => new Formula.Fraction(a, b);
    private static Formula InInterval(Formula t) =>
        new Formula.Relation(t, FormulaRelationOperator.MemberOf, Call("Icc", D(0), D(1)));
    private static Formula Mix(Formula t) => Call("mix", X("a"), X("b"), t);
    private static Formula Gap => Abs(Sub(X("p"), X("q")));
    private static Formula Mixture(Formula t) => Seq(
        Open, D(1), Minus, t, Close, Cdot, Sp, X("a"), Plus, t, Cdot, Sp, X("b"));

    private static Formula Probabilities(Formula body) =>
        All("p", Real, All("q", Real, Imp(And(InInterval(X("p")), InInterval(X("q"))), body)));

    private static Formula Presentation(string name)
    {
        Formula a = X("a"), b = X("b"), x = X("x"), y = X("y"), t = X("T");
        Formula distance = Call("counterDistance", Mix(X("p")), Mix(X("q")));
        Formula left = X("witnessLeft"), right = X("witnessRight");
        Formula exactGap = Fr(D(2, 7, 3), Seq(D(2, 0, 4, 8), Cdot, Sqrt, Grp(D(3))));
        return name switch
        {
            "binary_feature_bound" => All("a", X("Bloch"), All("b", X("Bloch"),
                Imp(And(LeTo(new Formula.Norm(a), D(1)), LeTo(new Formula.Norm(b), D(1))),
                    Probabilities(LeTo(Abs(Sub(Call("feature", Mixture(X("p"))),
                        Call("feature", Mixture(X("q"))))), Gap))))),
            "counter_binary" => All("a", X("Ball"), All("b", X("Ball"),
                Probabilities(LeTo(distance, Gap)))),
            "counter_data_processing" => All("T", X("BallMap"), All("x", X("Ball"),
                All("y", X("Ball"), LeTo(Call("counterDistance", Call("act", t, x), Call("act", t, y)),
                    Call("counterDistance", x, y))))),
            "diameter_calibration" => All("a", X("Ball"), All("b", X("Ball"),
                Imp(EqTo(new Formula.Norm(Sub(b, a)), D(2)), Probabilities(EqTo(distance, Gap))))),
            "strict_witness" => And(EqTo(Call("traceDistance", left, right), Fr(D(1), D(1, 6))),
                And(LeTo(exactGap, Call("counterDistance", left, right)),
                    new Formula.Relation(Fr(D(1), D(1, 6)), FormulaRelationOperator.LessThan, exactGap))),
            "result" => new Formula.Not(X("claim")),
            _ => throw new System.ArgumentException("Unknown theorem presentation.", nameof(name)),
        };
    }
}

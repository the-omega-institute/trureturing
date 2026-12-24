using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class MannaMandalTuraThresholdIntegralityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuadraticForms/mannamandaltura2026thresholdmasteridentity");

    public DocumentDefinition Create()
    {
        var a = V("a"); var b = V("b"); var c = V("c"); var t = V("t");
        var i = V("i"); var u = V("u"); var v = V("v");
        var r = V("r"); var s = V("s"); var z = V("z");
        var q = V("q"); var x = V("X"); var lam = V("lambda"); var k = V("k");
        var n = Call("sizes", a, b, c, t);
        var vertex = Call("Vertex", a, b, c, t);
        var graph = Call("graph", a, b, c, t);
        var integral = Call("integral", a, b, c, t);
        var cubic = Call("cubic", a, b, c);
        var scaled = Call("scaledCubic", a, b, c);
        var ar = Cast(a, R); var br = Cast(b, R); var cr = Cast(c, R); var tr = Cast(t, R);
        var az = Cast(a, Z); var bz = Cast(b, Z); var cz = Cast(c, Z);
        var d = Sub(az, D(1)); var h = Sub(cz, D(1));
        var dr = Mul(D(2), Paren(Sub(ar, D(1)))); var hr = Mul(D(2), Paren(Sub(cr, D(1))));
        var rootFactors = Mul(Paren(Sub(x, C(r))), Paren(Sub(x, C(s))), Paren(Sub(x, C(z))));
        var localFactors = Mul(Pow(Paren(Add(x, C(D(2)))), Sub(a, D(1))),
            Pow(x, Sub(b, D(1))), Pow(Paren(Add(x, C(D(2)))), Sub(c, D(1))),
            Pow(Paren(Add(x, C(D(1)))), Sub(t, D(1))));
        var quotient = Matrix([d, D(0), cz], [D(0), D(0), cz], [az, bz, h]);
        var E = Call("eccentricityMatrix", Call("false"), graph);
        var fa = Sub(Mul(D(2), Pow(k, D(2))), D(1));
        var fb = Mul(Pow(k, D(2)), Paren(Sub(Mul(D(4), Pow(k, D(2))), D(1))));
        var faz = Cast(fa, Z); var kz = Cast(k, Z);
        var familyFactors = Mul(Paren(Sub(x, C(Sub(Negate(faz), D(1))))),
            Paren(Sub(x, C(Sub(faz, kz)))), Paren(Sub(x, C(Add(faz, kz)))));
        var printed = Call("printedTripleClaim");
        var maxRun = Call("max", Call("fst", u), Call("fst", v));

        return DocumentDefinition.Create(ScribeNode.Create(
            "The maximum-endpoint eccentricity spectrum of four-run threshold graphs has a complete cubic test.",
            H("Four-run threshold eccentricity integrality"),
            Blocks(
                Def("sizes", "Run sizes",
                    All4(Eq(n, Seq(OpenBracket, a, Comma, b, Comma, c, Comma, t, CloseBracket))),
                    "The zero-based labels are the runs S₁, T₁, S₂, T₂ in chronological order."),
                Def("Vertex", "Run coordinates",
                    All4(Eq(vertex, Seq(Sigma, Sp, i, Colon, Sp, Call("Fin", D(4)), Comma, Sp,
                        Call("Fin", App(n, i))))),
                    "Each run contains precisely its specified number of vertices."),
                Def("graph", "Threshold creation graph",
                    All4(All("u", vertex, All("v", vertex, Iff(Call("Adj", graph, u, v),
                        And(Seq(u, Sp, Neq, Sp, v),
                            Or(Eq(maxRun, D(1)), Eq(maxRun, D(3)))))))),
                    "Distinct vertices are adjacent exactly when the later run is dominating. Within a dominating run all distinct vertices are adjacent. This realizes the creation pattern 0ᵃ1ᵇ0ᶜ1ᵗ."),
                Def("cubic", "Monic half-eigenvalue polynomial",
                    All3(Eq(cubic, Add(Pow(x, D(3)),
                        Mul(C(Sub(D(2), Paren(Add(az, cz)))), Pow(x, D(2))),
                        Mul(C(Sub(Sub(Mul(Paren(d), Paren(h)), Mul(cz, az)), Mul(cz, bz))), x),
                        C(Mul(bz, cz, Paren(d)))))),
                    "This integer polynomial is p(y)=y(y−(a−1))(y−(c−1))−cay−cb(y−(a−1))."),
                Def("scaledCubic", "Characteristic cubic on the three earlier runs",
                    All3(Eq(scaled, Sub(Sub(Mul(x, Paren(Sub(x, C(dr))), Paren(Sub(x, C(hr)))),
                        Mul(C(Mul(D(4), cr, ar)), x)),
                        Mul(C(Mul(D(4), cr, br)), Paren(Sub(x, C(dr))))))),
                    "At a complex scalar λ this polynomial evaluates to 8p(λ/2)."),
                Thm("spectrum_factor", "Full characteristic polynomial",
                    All4(Positive4(And(Call("Connected", graph),
                        And(Eq(Call("charpoly", quotient), cubic),
                            Eq(Call("charpoly", E),
                                Mul(scaled, Paren(Sub(x, C(Sub(tr, D(1))))), localFactors)))))),
                    "Theorem 13.5 and Conjecture 13.6 are in Section 13.2 on PDF page 17 of arXiv:2610.22838v1. Use the maximum-endpoint eccentricity matrix eccentricityMatrix(false,G). The final run is universal and has eccentricity one. Every earlier vertex has a nonneighbor in S₂ or S₁ even when one of those runs is a singleton. Its distance to that nonneighbor is two via the final clique. The final clique has zero cross entries with the earlier runs.",
                    "Positivity of each run gives four nonempty maximal creation runs. Dropping any one positivity condition admits a zero run. For run sizes n₁=a, n₂=b, n₃=c, n₄=t, the displayed product has degree 4+Σᵢ max(nᵢ−1,0) because natural subtraction truncates the exponents. The graph polynomial has degree Σᵢ nᵢ, so the displayed degree exceeds it by the number of empty runs. The splitting and integrality criteria here are stated on the positive four-run domain.",
                    "For each run separate a representative coordinate from the other coordinates. The change of basis has determinant one, with incidence of the run representatives in the lower left block. Conjugating gives an upper triangular block matrix with the run-constant quotient and a local diagonal. The former is twice the displayed three-by-three matrix together with the final scalar t−1. The latter has entries −2, 0, −2, −1 with multiplicities a−1, b−1, c−1, t−1. Expanding the quotient determinant gives the characteristic polynomial above."),
                Def("integral", "Integral eccentricity spectrum",
                    All4(Iff(integral, All("lambda", Complex,
                        Imp(Eq(Call("aeval", lam, Call("charpoly", E)), D(0)),
                            Ex("z", Z, Eq(lam, Cast(z, Complex))))))),
                    "Every complex characteristic root of the real eccentricity matrix is the image of an integer. Its entries are symmetric, so this is the usual spectral integrality condition."),
                Thm("integral_iff_cubic", "Exact integer splitting criterion",
                    All4(Positive4(Iff(integral,
                        Ex("r", Z, Ex("s", Z, Ex("z", Z, Eq(cubic, rootFactors))))))),
                    "All the local factors are integral. The three remaining eigenvalues are twice the roots of p. If twice a root is integral, the root is rational and is integral over the integers because p is monic. The integral root theorem makes the root an integer. The cubic splits over the complex numbers, and hence its three roots counted with multiplicity are integers precisely under the stated factorization."),
                Thm("integral_iff_diophantine", "Integer coefficient equations",
                    All4(Positive4(Iff(integral, Ex("r", Z, Ex("s", Z, Ex("z", Z,
                        And(Eq(Add(r,s,z), Sub(Add(az,cz),D(2))),
                            And(Eq(Add(Mul(r,s),Mul(r,z),Mul(s,z)),
                                    Sub(Sub(Mul(Paren(d),Paren(h)),Mul(cz,az)),Mul(cz,bz))),
                                Eq(Mul(r,s,z), Negate(Mul(bz,cz,Paren(d)))))))))))),
                    "Equating the coefficients of the three linear factors yields the three Viète equations. If a≥2 the nonzero integer roots are signed divisors of bc(a−1). Enumerating these divisors and testing the equations is a finite complete test for arbitrary positive b,c,t."),
                Thm("integral_iff_singleton", "Singleton first run",
                    All("b", N, All("c", N, All("t", N,
                        Imp(And(Pos(b), And(Pos(c), Pos(t))),
                            Iff(Call("integral", D(1), b,c,t),
                                Ex("q", Z, Eq(Pow(q,D(2)),
                                    Add(Pow(Paren(h),D(2)), Mul(D(4),cz,Paren(Add(D(1),bz))))))))))),
                    "At a=1 the cubic has a zero root. The remaining roots have sum c−1 and product −c(1+b). They are integers exactly when the quadratic discriminant is a square. Its square root has the same parity as c−1, as follows by reducing both squares modulo four."),
                Def("printedTripleClaim", "Printed example",
                    Iff(printed, Ex("t", N, And(Pos(t), Call("integral", D(7),D(5),D(6),t)))),
                    "Conjecture 13.6 asserts that the printed triple is integral for every positive final run. This proposition isolates the implied existence of one such final run."),
                Refutation("not_printedTripleClaim", "The printed triple fails",
                    Seq(Neg, Sp, printed),
                    "For (7,5,6) the half-eigenvalue polynomial is y³−11y²−42y+180. Its reduction modulo eleven is y³+2y+4. Testing all eleven residue classes gives no zero, so the polynomial has no integer root. Every positive final clique therefore gives a nonintegral eccentricity spectrum."),
                Thm("infinite_family", "An unbounded family of integral graphs",
                    All("k",N, Imp(Seq(D(1),Sp,Leq,Sp,k),
                        And(Pos(fa), And(Pos(fb), And(Seq(k,Sp,Leq,Sp,fa),
                            And(Eq(Call("cubic",fa,fb,D(1)), familyFactors),
                                All("t",N,Imp(Pos(t),Call("integral",fa,fb,D(1),t))))))))),
                    "For k≥1 set a=2k²−1, b=k²(4k²−1), c=1. The displayed cubic identity gives the three integer roots −a−1, a−k, a+k with multiplicity. At k=1 these are −2, 0, 2 for the triple (1,3,1). At k=0 both a and b are zero in natural arithmetic, so the positivity threshold is sharp. The first run is at least k, so infinitely many positive triples work for every positive final run.")
            )));
    }

    private static DocumentBlock Def(string name, string title, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create("threshold-eccentricity-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static DocumentBlock Thm(string name, string title, Formula formula, params string[] prose) =>
        Describe.Lean(DescribeId.Create("threshold-eccentricity-" + name.Replace("_","-")),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks([.. prose.Select(p => Paragraph(Text(p)))]),
            DescribeRole.Theorem);

    private static DocumentBlock Refutation(string name, string title, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create("threshold-eccentricity-printed-refutation"),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("manna-mandal-tura-2026-threshold-eccentricity-integrality"), ResolutionKind.Refuted));

    private static Formula N => Seq(Mathbb, Grp(V("N")));
    private static Formula Z => Seq(Mathbb, Grp(V("Z")));
    private static Formula R => Seq(Mathbb, Grp(V("R")));
    private static Formula Complex => Seq(Mathbb, Grp(V("C")));
    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        args.Length == 0 ? Seq(Operatorname, Grp(V(name))) : App(Seq(Operatorname, Grp(V(name))), args);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [..args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula All3(Formula f) => All("a",N,All("b",N,All("c",N,f)));
    private static Formula All4(Formula f) => All3(All("t",N,f));
    private static Formula Pos(Formula f) => Seq(D(0),Sp,Lt,Sp,f);
    private static Formula Positive4(Formula f) =>
        Imp(And(Pos(V("a")),And(Pos(V("b")),And(Pos(V("c")),Pos(V("t"))))),f);
    private static Formula C(Formula x) => Call("C", x);
    private static Formula Cast(Formula x, Formula type) => Seq(Open,x,Colon,Sp,type,Close);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Paren(Formula f) => Seq(Open,f,Close);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Paren(a),FormulaLogicOperator.And,Paren(b));
    private static Formula Or(Formula a, Formula b) => new Formula.Logic(Paren(a),FormulaLogicOperator.Or,Paren(b));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Paren(a),FormulaLogicOperator.Implies,Paren(b));
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(Paren(a),FormulaLogicOperator.Iff,Paren(b));
    private static Formula Join(Formula separator, Formula[] xs) =>
        Seq([..xs.SelectMany((value,index) => index == 0 ? new[]{value} : new[]{separator,value})]);
    private static Formula Add(params Formula[] xs) => Join(Seq(Sp,Plus,Sp),xs);
    private static Formula Sub(Formula a, Formula b) => Seq(a,Sp,Minus,Sp,b);
    private static Formula Mul(params Formula[] xs) => Join(Seq(Sp,Cdot,Sp),xs);
    private static Formula Negate(Formula a) => Seq(Minus,Paren(a));
    private static Formula Pow(Formula a, Formula b) => new Formula.Power(a,b);
    private static Formula Matrix(params Formula[][] rows) =>
        Seq(Begin,Grp(V("pmatrix")),Join(RowBreak,[.. rows.Select(row => Join(Amp,row))]),End,Grp(V("pmatrix")));
}

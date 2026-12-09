using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamily;

internal sealed class SequentialRestrictionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SetFamily/SequentialRestriction.";
    private static Formula V(string name) => F.Id(name);
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, V(name), Colon, Sp, type, Comma, Sp, body);
    private static Formula Imp(Formula a, Formula b) => Seq(Grp(a), Sp, Rightarrow, Sp, b);
    private static Formula And(Formula a, Formula b) => Seq(Grp(a), Sp, Land, Sp, Grp(b));
    private static Formula U(Formula j) => Call("U", j);
    private static Formula X(Formula i) => Call("X", i);
    private static Formula R(Formula i) => Call("r", i);
    private static Formula E(Formula j) => Call("e", j);
    private static Formula Res(Formula a, Formula b, Formula x) => Call("rho", a, b, x);
    private static Formula Inter(Formula a, Formula b) => Call("Intersection", a, b);
    private static Formula Lt(Formula a, Formula b) => Seq(a, Sp, F.Lt, Sp, b);
    private static Formula Le(Formula a, Formula b) => Seq(a, Sp, Leq, Sp, b);
    private static Formula Eq(Formula a, Formula b) => Seq(a, Sp, F.Eq, Sp, b);

    public DocumentDefinition Create()
    {
        var i = V("i"); var j = V("j"); var k = V("k"); var t = V("t"); var n = V("n");
        var one = D(1);
        var pair = All("i", Seq(Mathbb, Grp(V("N"))), Imp(Lt(i, n), All("k", Seq(Mathbb, Grp(V("N"))),
            Imp(And(Lt(k, n), Lt(i, k)), Eq(Res(Inter(X(i), X(k)), X(i), R(i)),
                Res(Inter(X(i), X(k)), X(k), R(k)))))));
        var attach = All("t", Seq(Mathbb, Grp(V("N"))), Imp(And(Le(one, t), Lt(Seq(t, Plus, one), n)),
            Seq(Inter(X(t), U(t)), Sp, Neq, Sp, Emptyset)));
        var preservation = All("j", Seq(Mathbb, Grp(V("N"))), Imp(And(Le(one, j), Le(j, n)),
            All("i", Seq(Mathbb, Grp(V("N"))), Imp(Lt(i, j), Eq(Res(X(i), U(j), E(j)), R(i))))));
        var overlap = All("j", Seq(Mathbb, Grp(V("N"))), Imp(And(Le(one, j), Lt(j, n)),
            Eq(Res(Inter(U(j), X(j)), U(j), E(j)), Res(Inter(U(j), X(j)), X(j), R(j)))));
        var statement = All("V", V("Type"), All("R", Call("RestrictionSystem", V("V")),
            All("H", Call("Set", Call("Set", V("V"))), All("n", Seq(Mathbb, Grp(V("N"))),
            All("X", Seq(Seq(Mathbb, Grp(V("N"))), Sp, Rightarrow, Sp, Call("Set", V("V"))),
            All("r", Seq(Forall, Sp, i, Sp, F.Lt, Sp, n, Comma, Sp, Call("Data", V("R"), X(i))),
                Imp(Seq(Neg, Sp, Call("WeakGammaCycle", V("H"))),
                Imp(All("i", Seq(Mathbb, Grp(V("N"))), Imp(Lt(i, n), Seq(X(i), Sp, InMacro, Sp, V("H")))),
                Imp(pair, Imp(attach, And(preservation, overlap)))))))))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Conditional binary merging preserves all finite prefix marginals over gamma-acyclic scopes.",
            H("Sequential preservation in a restriction system"),
            Blocks(
                Describe.Lean(DescribeId.Create("sequential-restriction-system"),
                    DeclarationHandle.Create(Prefix + "RestrictionSystem"), H("The data and local law"),
                    StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("For an arbitrary type V, a restriction system supplies a type D(A) for "
                        + "every subset A of V, and a map rho(A,B):D(B) to D(A) for each inclusion A subset B. "
                        + "The maps obey rho(A,A)(x)=x and rho(A,B)(rho(B,C)(x))=rho(A,C)(x) whenever "
                        + "A subset B subset C. Lean inclusion proofs are propositionally irrelevant; they do not "
                        + "select different maps. Both the scope universe and the data universe are arbitrary.")),
                        Paragraph(Text("It also supplies a total curried map W(A,B):D(A) to D(B) to D(A union B), "
                        + "equivalently a map on the product of the two input types. If rho(A intersection B,A)(x) "
                        + "equals rho(A intersection B,B)(y), both restrictions of W(A,B)(x,y) recover their inputs: "
                        + "rho(A,A union B)(W(A,B)(x,y))=x and rho(B,A union B)(W(A,B)(x,y))=y. "
                        + "This conditional law holds for every pair of scopes and states. No associativity, "
                        + "commutativity, uniqueness of gluing, separatedness or terminality of D(empty) is required."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("sequential-prefix-union"),
                    DeclarationHandle.Create(Prefix + "prefixUnion"), H("The actual prefix scopes"),
                    StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Write U(j)=union of X(i) over i<j. The definition sets U(0)=empty, "
                        + "U(1)=X(0), and U(j+2)=U(j+1) union X(j+1). Thus the initial scope equality is "
                        + "definitional and the positive successor equality is definitional. Membership is exactly "
                        + "existence of an index i<j containing the point. Scopes may repeat; occurrence indices "
                        + "remain distinct even when their scope values coincide."))), DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("scope-in-prefix"),
                    DeclarationHandle.Create(Prefix + "scope_in_prefix"), H("Earlier scopes are included"),
                    StatementSource.FromAuthor(Disp(All("V", V("Type"),
                        All("X", Seq(Seq(Mathbb, Grp(V("N"))), Sp, Rightarrow, Sp, Call("Set", V("V"))),
                        All("i", Seq(Mathbb, Grp(V("N"))), All("j", Seq(Mathbb, Grp(V("N"))),
                            Imp(Lt(i, j), Seq(X(i), Sp, Subseteq, Sp, U(j))))))))), AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("For i<j the map scope_in_prefix is the set inclusion X(i) subset U(j). "
                        + "It is the inclusion supplied to the marginal restriction in the theorem."))), DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("sequential-restriction-evaluation"),
                    DeclarationHandle.Create(Prefix + "evaluate"), H("Finite evaluation without default data"),
                    StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("For n a natural number, X a sequence of scopes, and supplied states "
                        + "r(i) in D(X(i)) only for i<n, define e(j) in D(U(j)) for 1<=j<=n. Set e(1)=r(0) "
                        + "and e(j+1)=W(U(j),X(j))(e(j),r(j)) for 1<=j<n. The base and positive successor "
                        + "scope equalities above implement the required dependent transports by definitional "
                        + "equality. No state at or beyond n is chosen, and there is no value e(0). "
                        + "A finite scope family extends to the natural-number representation by repeating X(0) "
                        + "when n>=1; all hypotheses and conclusions ignore the tail."))), DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("gamma-sequential-restriction-preservation"),
                    DeclarationHandle.Create(Prefix + "sequential_preservation"), H("Every marginal and next whole overlap"),
                    StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text("In the displayed formula R is the complete restriction system just defined; "
                            + "Data(R,X(i)) denotes its scope fiber, rho(A,B,x) denotes restriction of x from B to A, "
                            + "Intersection denotes set intersection, and U,e are the prefix and evaluation definitions above. For every n>=1, assume "
                            + "X(i) belongs to H for i<n, H has no WeakGammaCycle, and every i<k<n has equal "
                            + "restrictions on the entire X(i) intersection X(k). Require a nonempty attachment "
                            + "X(t) intersection U(t) only for 1<=t and t+1<n. Then every 1<=j<=n preserves "
                            + "each occurrence i<j, and every 1<=j<n agrees with its next state on the entire "
                            + "U(j) intersection X(j). The Lean theorem also admits n=0, where both ranges are empty.")),
                        Paragraph(Text("The proof directly applies the frozen no_weakGammaCycle_iff_finiteConnectedCover "
                            + "equivalence. The finite set S(j) of distinct scope values X(i), i<j, has union U(j). "
                            + "Its own intersection graph is connected: the singleton base needs no point of X(0); "
                            + "at each earlier attachment a point lies in a new scope and some old scope. Old paths "
                            + "map into the enlarged graph; equality of the two scope values gives a length-zero path, "
                            + "and distinct values give an actual intersection edge. Only t<j is used, so when j<n "
                            + "the hypothesis t+1<n supplies exactly the needed attachments.")),
                        Paragraph(Text("For a positive j<n the cover theorem chooses k<j with Y=U(j) intersection "
                            + "X(j) contained in X(k). Put Z=X(k) intersection X(j); then Y subset Z. The restriction "
                            + "calculation is rho(Y,U(j))(e(j))=rho(Y,X(k))(r(k))="
                            + "rho(Y,Z)(rho(Z,X(k))(r(k)))=rho(Y,Z)(rho(Z,X(j))(r(j)))="
                            + "rho(Y,X(j))(r(j)). Its first equality uses the already proved k marginal and coherence; "
                            + "its middle equality uses the given pairwise compatibility. This proves the next whole "
                            + "overlap before any claim about the next merge. The two conditional W marginals then "
                            + "preserve U(j) and X(j); coherence preserves every earlier X(i). Induction begins with "
                            + "restriction identity at e(1)=r(0).")),
                        Paragraph(Text("The final attachment is unnecessary: no cover application needs connectivity "
                            + "of S(n). In particular the last scope may be empty or disjoint. Equality on an empty "
                            + "overlap is still an actual equality in D(empty), which can have multiple elements. "
                            + "The ambient type, H, each scope and every data fiber may be empty or infinite; only "
                            + "the evaluated sequence is finite. Only supplied states and actual W outputs are used.")),
                        Paragraph(Text("The motivating literature is Albert Atserias and Phokion G. Kolaitis, "
                            + "Gamma Acyclicity, Annotated Relations, and Consistency Witness Functions, ICDT 2026, "
                            + "Section 6 and its Claim 1 mechanism, DOI 10.4230/LIPIcs.ICDT.2026.16, CC BY 4.0. "
                            + "The present arbitrary restriction-system statement is not quoted as that paper's "
                            + "verbatim finite annotated-relation theorem. Establishing the total local W law for "
                            + "arbitrary-scope finitely supported weighted relations is a separate unproved model "
                            + "bridge. No equality across different W, arbitrary binary tree, infinite evaluation "
                            + "or physical-realization conclusion follows here."))), DescribeRole.Theorem))));
    }
}

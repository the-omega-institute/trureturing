using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamily;

internal sealed class SequentialRestrictionNecessityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SetFamily/SequentialRestrictionNecessity.";
    private static Formula V(string name) => F.Id(name);
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, V(name), Colon, Sp, type, Comma, Sp, body);
    private static Formula Imp(Formula a, Formula b) => Seq(Grp(a), Sp, Rightarrow, Sp, b);
    private static Formula And(Formula a, Formula b) => Seq(Grp(a), Sp, Land, Sp, Grp(b));
    private static Formula Eq(Formula a, Formula b) => Seq(a, Sp, F.Eq, Sp, b);
    private static Formula Lt(Formula a, Formula b) => Seq(a, Sp, F.Lt, Sp, b);
    private static Formula Le(Formula a, Formula b) => Seq(a, Sp, Leq, Sp, b);
    private static Formula Inter(Formula a, Formula b) => Call("Intersection", a, b);
    private static Formula X(Formula i) => Call("X", i);
    private static Formula U(Formula j) => Call("U", j);
    private static Formula R(Formula i) => Call("r", i);
    private static Formula E(Formula j) => Call("e", j);
    private static Formula Res(Formula a, Formula b, Formula x) => Call("rho", a, b, x);

    public DocumentDefinition Create()
    {
        var nat = Seq(Mathbb, Grp(V("N")));
        var i = V("i"); var j = V("j"); var k = V("k"); var t = V("t"); var n = V("n");
        var pair = All("i", nat, Imp(Lt(i, n), All("k", nat,
            Imp(And(Lt(k, n), Lt(i, k)), Eq(Res(Inter(X(i), X(k)), X(i), R(i)),
                Res(Inter(X(i), X(k)), X(k), R(k)))))));
        var attachment = All("t", nat, Imp(And(Le(D(1), t), Lt(t, n)),
            Seq(Inter(X(t), U(t)), Sp, Neq, Sp, Emptyset)));
        var preservation = All("j", nat, Imp(And(Le(D(1), j), Le(j, n)),
            All("i", nat, Imp(Lt(i, j), Eq(Res(X(i), U(j), E(j)), R(i))))));
        var overlap = All("j", nat, Imp(And(Le(D(1), j), Lt(j, n)),
            Eq(Res(Inter(U(j), X(j)), U(j), E(j)), Res(Inter(U(j), X(j)), X(j), R(j)))));
        var contract = All("R", Call("RestrictionSystem", V("V")), All("n", nat,
            All("X", Seq(nat, Sp, Rightarrow, Sp, Call("Set", V("V"))),
            All("r", Seq(Forall, Sp, i, Sp, F.Lt, Sp, n, Comma, Sp, Call("Data", V("R"), X(i))),
                Imp(All("i", nat, Imp(Lt(i, n), Seq(X(i), Sp, InMacro, Sp, V("H")))),
                Imp(pair, Imp(attachment, And(preservation, overlap))))))));
        var definition = All("V", V("Type"), All("H", Call("Set", Call("Set", V("V"))),
            Seq(Call("UniversalSequentialPreservation", V("H")), Sp, Iff, Sp, Grp(contract))));
        var characterization = All("V", V("Type"), All("H", Call("Set", Call("Set", V("V"))),
            Seq(Call("UniversalSequentialPreservation", V("H")), Sp, Iff, Sp,
                Call("FiniteConnectedCoverProperty", V("H")))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Universal sequential preservation is characterized by finite connected intersection covers.",
            H("The operational characterization of finite connected covers"),
            Blocks(
                Describe.Lean(DescribeId.Create("universal-sequential-preservation"),
                    DeclarationHandle.Create(Prefix + "UniversalSequentialPreservation"),
                    H("The universal bounded contract"), StatementSource.FromAuthor(Disp(definition)),
                    AssessedProvenance.FromRepo(), Blocks(
                        Paragraph(Text("The scope type V and the data universe are independent and arbitrary. "
                            + "R ranges over every RestrictionSystem on V: data on every subset, coherent restriction "
                            + "maps, and a total merge with both marginal laws whenever the entire overlap agrees. "
                            + "For every natural n, X is a scope sequence and r(i) is supplied only for i<n. "
                            + "All X(i) with i<n belong to H, every i<k<n agrees on the complete intersection, "
                            + "and every 1<=t<n has a nonempty attachment to its accumulated prefix.")),
                        Paragraph(Text("In the formula U(j)=prefixUnion(X,j) and e(j)=evaluate(R,X,r,j) are "
                            + "the existing bounded definitions. Thus U(0)=empty, U(1)=X(0), and "
                            + "U(j+2)=U(j+1) union X(j+1); e(1)=r(0), and positive successors use the actual "
                            + "supplied merge. rho(A,B,x) restricts x from B to A. Every 1<=j<=n preserves "
                            + "every occurrence i<j, and every 1<=j<n agrees with r(j) on U(j) intersection X(j). "
                            + "The n=0 ranges are empty. No state outside the bounded input is selected."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("sequential-preservation-cover-characterization"),
                    DeclarationHandle.Create(Prefix + "universalSequentialPreservation_iff_finiteConnectedCover"),
                    H("Necessary and sufficient geometry"), StatementSource.FromAuthor(Disp(characterization)),
                    AssessedProvenance.FromRepo(), Blocks(
                        Paragraph(Text("FiniteConnectedCoverProperty means that for every finite nonempty "
                            + "subfamily S of H whose own intersection graph is connected, and every C in H, "
                            + "some B in S contains C intersection union(S). The graph has an edge exactly "
                            + "between distinct scopes with nonempty intersection. V, H, and their scopes may "
                            + "be empty or infinite; the sequences and tested subfamilies are finite.")),
                        Paragraph(Text("For sufficiency, no_weakGammaCycle_iff_finiteConnectedCover supplies "
                            + "absence of a weak gamma-cycle. sequential_preservation then supplies precisely "
                            + "the two conclusion ranges. Its attachment premise only asks for t+1<n; "
                            + "the universal contract supplies each of these from its premise t<n.")),
                        Paragraph(Text("For necessity, a weak gamma-cycle has k>=3 original scopes Y(i) and "
                            + "cyclic intersection points a(i). The two exclusions say that alpha=a(0) occurs "
                            + "only on Y(0),Y(1), and beta=a(1) only on Y(1),Y(2). A scope A is observed by "
                            + "the subset of Fin(2) whose coordinates map to alpha or beta inside A. Its data "
                            + "are all Boolean relations on assignments to that trace, lifted with ULift into "
                            + "the independently specified data universe. Empty relations remain valid data, "
                            + "and the empty trace has two relation states.")),
                        Paragraph(Text("Restrictions are direct images under Set.domRestrict₂. The total merge "
                            + "directly uses NaturalJoin.naturalJoin with the explicit constant Bool value family. "
                            + "NaturalJoin.naturalJoin_greatest supplies the two automatic marginal inclusions. "
                            + "Equality of overlap projections supplies a matching tuple for each given input "
                            + "tuple. Set.iUnionLift and Set.iUnionLift_mk glue those compatible assignments "
                            + "and recover both restrictions, proving both marginal equalities on every scope "
                            + "pair and every compatible input pair. Identity and composition hold for all "
                            + "restriction maps. These laws include empty scopes, overlaps and relations.")),
                        Paragraph(Text("Use the original order Y(2),...,Y(k-1),Y(0),Y(1). Each attachment is "
                            + "witnessed already in its preceding scope by the cyclic point; this includes k=3. "
                            + "Every earlier input is the full relation, and the final input is the diagonal "
                            + "of constant assignments. Each earlier trace is a subsingleton, so projecting "
                            + "the diagonal to every earlier overlap gives the full relation there. This proves "
                            + "all pairwise input equalities on the actual complete intersections.")),
                        Paragraph(Text("Induction on the actual evaluate definition makes every prefix before "
                            + "the final input full. At prefix count j=k-1, alpha occurs through Y(0) and beta "
                            + "through Y(2), and both also lie in the next scope Y(1). Hence the full prefix "
                            + "restricts to all Boolean assignments on the final overlap, while the last input "
                            + "restricts to the diagonal. The assignment 01 separates them. This contradicts "
                            + "the required Q equality at j=k-1 and proves necessity. The diagonal is a joint "
                            + "for the selected input relations; the obstruction concerns the demanded "
                            + "intermediate complete-overlap equality, not existence of a joint.")),
                        Paragraph(Text("Albert Atserias and Phokion G. Kolaitis, Gamma Acyclicity, Annotated "
                            + "Relations, and Consistency Witness Functions, ICDT 2026, Theorems 14 and 15 "
                            + "and Corollary 16, DOI 10.4230/LIPIcs.ICDT.2026.16, CC BY 4.0, supply the "
                            + "finite annotated necessity and characterization as prior work. The present "
                            + "theorem is the arbitrary-scope universal restriction-system formulation. "
                            + "It adds no finiteness, nonemptiness, terminal empty fiber, unique merge or "
                            + "algebraic operation hypothesis. It supplies no weighted-relation, quantum, "
                            + "semijoin formula or physical-realization claim."))), DescribeRole.Theorem))));
    }
}

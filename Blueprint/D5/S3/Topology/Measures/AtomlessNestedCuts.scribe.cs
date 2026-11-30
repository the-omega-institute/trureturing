using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class AtomlessNestedCutsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One compatible measurable family realizes every intermediate mass and its exact distance.",
        H("Nested cuts in a finite atomless carrier"),
        Blocks(
            Describe.Lean(DescribeId.Create("exists-nested-cuts"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/AtomlessNestedCuts.exists_nested_cuts"),
                H("A coherent interval of measurable cuts"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let X be an arbitrary measurable space, nu any measure, and s a measurable set with nu(s) finite. Assume genuine positive-set splitting for the restricted measure nu restricted to s, in the precise IsAtomless sense of AtomlessMassPort. "
                        + "There is one function F from the real numbers to sets in X with F(0) literally empty and F(1) literally s. Every F(t) is measurable and contained in s. "
                        + "Whenever t is at most u and u is at most one, F(t) is contained in F(u). For every t between zero and one, nu.real(F(t))=t*nu.real(s). "
                        + "For every t and u between zero and one, nu.real(F(t) symmetric-difference F(u))=abs(t-u)*nu.real(s). "
                        + "Here nu.real(A) is the real value of the measure of A. All sets used in these identities have finite measure because they are contained in s.")),
                    Paragraph(Text(
                        "The same actual family satisfies endpoints, nestedness and both measure identities. It is not a separately chosen subset for each target mass. "
                        + "The ambient measure may be infinite, and X need not be countably generated, standard Borel, complete, topological or equipped with measurable singletons. Empty and zero-mass carriers remain in scope.")),
                    Paragraph(Text(
                        "Apply the exact-mass supplier to halve each measurable cell. The two children have equal mass, are disjoint and cover their parent. At depth n, every cell has mass two to the power minus n times the carrier mass. "
                        + "The ordered prefix with m cells agrees exactly with the prefix of length twice m at the next depth. For a real t in the unit interval use the prefix of length floor(t*2^n). "
                        + "These prefixes increase with n and with t. Their countable union is measurable; the normalized floor masses converge to t, so continuity from below gives the exact mass. "
                        + "Set the endpoint at one literally equal to s. Nestedness turns the symmetric difference into the appropriate measurable set difference, whose mass is the difference of the two cut masses.")),
                    Paragraph(Text(
                        "Only the restriction to s is made finite in the proof. On every subset of s its measure agrees with the original measure, transferring both exact identities to nu without an ambient finiteness assumption. "
                        + "The exact-mass selection is reused from the attributed Atlas supplier. The compatible dyadic construction is classical mathematics; no literature-originality or effective selection claim is asserted.")),
                    Paragraph(Text(
                        "For the measure algebra of the carrier, the equivalence classes of F(t) form a constant-speed segment for symmetric-difference distance. An ordinary weighted application takes a finite genuinely atomless measure with density abs(g-f)^p, and replaces f by g on F(t). "
                        + "The integral of abs(h(t)-h(u))^p is then abs(t-u) times the integral of abs(g-f)^p. For zero less than p at most one this gives the corresponding constant-speed segment in the integral-power metric after identifying functions equal almost everywhere. "
                        + "That application additionally requires the stated density measure and its genuine atomlessness; the present declaration proves the cut-family theorem, not the weighted-density transfer or a full Lp classification."))),
                DescribeRole.Theorem))));
}

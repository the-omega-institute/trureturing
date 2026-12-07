using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ArithUnits;

internal sealed class SVonNeumannRegularDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/ArithUnits/SVonNeumannRegular";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/bennis2026specialelements");
    private static readonly ProblemSlugRef Problem =
        ProblemSlugRef.Create("bennis-etal-2026-problem-2-9");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sums of two relative units detect when the relative regular elements form a subring.",
        H("Additive closure of relative von Neumann regular elements"),
        Blocks(
            Describe.Lean(DescribeId.Create("s-unit"),
                DeclarationHandle.Create(Gid + ".SUnit"), H("Relative invertibility"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("An element a of a commutative unital ring is S-invertible if ab belongs to the multiplicative submonoid S for some b in the ring."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("s-vnr"),
                DeclarationHandle.Create(Gid + ".SVNR"), H("Relative von Neumann regularity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("An element a is S-von Neumann regular if sa = a²x for some s in S and x in the ring."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("additive-criterion"),
                DeclarationHandle.Create(Gid + ".svnr_add_iff_sunit_pair"), H("Additive closure criterion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every commutative unital ring and multiplicative submonoid S, the S-von Neumann regular elements are additively closed exactly when every sum of two S-invertible elements is S-von Neumann regular.")),
                    Paragraph(Text("Relative units are regular. For the converse, take regular a and b and choose witnesses d in S, p and q with da = a²p and db = b²q. Set e = ap and f = bq. Then e² = de, f² = df, ea = da and fb = db.")),
                    Paragraph(Text("The elements v = a + d − e and z = b + d − f have complementary factors w = ep + d − e and l = fq + d − f with vw = zl = d². Hence the hypothesis supplies r in S and k with r(v + z) = (v + z)²k.")),
                    Paragraph(Text("For X = a + b use the multipliers P = e(d − f), Q = (d − e)f and T = ef. They identify X with v, z and v + z respectively after multiplication, and (P + Q + T)X = d²X. Multiplying the resulting square identities by the complementary factors or k gives X²[r(Pw + Ql) + d²Tk] = d⁴rX. The multiplier d⁴r belongs to S."))),
                DescribeRole.Theorem, new OpenProblemResolutionClaim(Problem, ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("subring-criterion"),
                DeclarationHandle.Create(Gid + ".svnr_subring_iff_sunit_pair"), H("Subring criterion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The regular set contains zero and one and is closed under negation and multiplication. The additive criterion therefore characterizes when this set is the carrier of a unital subring."))),
                DescribeRole.Theorem))));
}

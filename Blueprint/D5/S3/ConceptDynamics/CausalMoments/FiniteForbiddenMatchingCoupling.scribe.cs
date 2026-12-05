using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.CausalMoments;

internal sealed class FiniteForbiddenMatchingCouplingDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/ConceptDynamics/CausalMoments/FiniteForbiddenMatchingCoupling.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite couplings attain every forced diagonal minimum and construct a common Boolean response table with independent sources.",
        H("Finite forbidden matching couplings"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("is-coupling"),
                DeclarationHandle.Create(Prefix + "IsCoupling"),
                H("Finite probability couplings"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite type I and an ordered field K, IsCoupling p q pi states entrywise nonnegativity, row sums p and column sums q. It imposes no positivity assumption on individual marginals."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("diagonal-lower-bound"),
                DeclarationHandle.Create(Prefix + "diagonal_lower_bound"),
                H("Every diagonal has a forced lower bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every coupling pi of p and q with sum p equal to one, and every i in I, max(0,p(i)+q(i)-1) is at most pi(i,i). The mass outside row i and column i is 1-p(i)-q(i)+pi(i,i), which is nonnegative."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("repair-diagonal"),
                DeclarationHandle.Create(Prefix + "repair_diagonal"),
                H("Repair one diagonal without increasing another"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every coupling pi of p and q with sum p equal to one, and every i, there is a coupling rho with the same marginals, rho(i,i)=max(0,p(i)+q(i)-1), and rho(j,j) at most pi(j,j) whenever j differs from i. Put d=pi(i,i)-max(0,p(i)+q(i)-1) and let T be the mass outside row and column i. Then 0 <= d <= T. Multiply each off-block cell by d/T, subtract these transfers there, add their column and row sums along row i and column i, and subtract d from cell (i,i). When T=0, d=0 and every transfer vanishes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-minimal-diagonal"),
                DeclarationHandle.Create(Prefix + "exists_minimal_diagonal"),
                H("Attain all diagonal minima simultaneously"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite I, ordered field K, and nonnegative p,q : I to K each summing to one, one nonnegative coupling has all row sums p, all column sums q, and every diagonal equal to max(0,p(i)+q(i)-1). Start with the product p(i)q(j). Finite induction repairs one diagonal at a time. The universal lower bound and nonincrease preserve every previously attained diagonal."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("zero-forbidden-matching-iff"),
                DeclarationHandle.Create(Prefix + "zero_forbidden_matching_iff"),
                H("Forbid a matching exactly"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the same finite probability vectors and every bijection e : I to I, a coupling pi with pi(i,e(i))=0 for every i exists if and only if p(i)+q(e(i)) <= 1 for every i. Reindex the columns by e and apply simultaneous diagonal attainment. Taking e to be the identity gives the zero-diagonal characterization."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flip-alice"),
                DeclarationHandle.Create(Prefix + "flipAlice"),
                H("The forbidden Boolean-pair bijection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the four pairs (b,a) of Boolean values, flipAlice sends (b,a) to (b,not a). Applying it twice returns the original pair."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("alice-response"),
                DeclarationHandle.Create(Prefix + "aliceResponse"),
                H("One complete Alice response table"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given potential pairs x=(b0,a0) and y=(b1,a1), aliceResponse x y b equals a0 when b=b0 and equals a1 otherwise. A supported pair with b0=b1 has a0=a1, so this single table realizes both potential prescriptions."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("bob-response"),
                DeclarationHandle.Create(Prefix + "bobResponse"),
                H("Bob selects a potential output"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the same potential pair, bobResponse x y c equals b0 when c is false and b1 when c is true. Charlie returns his independent source label c for both Bob values."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("boolean-uc-model"),
                DeclarationHandle.Create(Prefix + "boolean_uc_model"),
                H("Independent sources reproduce both conditional readouts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every ordered field K, normalized nonnegative laws q0 and q1 on Boolean pairs, and a normalized nonnegative Charlie law r on Bool, assume q0(b,a)+q1(b,not a) <= 1 for all b,a. There exists one coupling pi of q0 and q1. The source weights pi(x,y)r(c) are nonnegative and sum to one. Every supported x,y satisfies (bobResponse x y c, aliceResponse x y (bobResponse x y c)) = x for c=false and =y for c=true. The two readout laws are exactly q0 and q1. For every a,b,c the observed cell is r(c)q_c(b,a), with the same Alice table at both values of c. The source labels are independent by their product weights. No condition is imposed on whether r has zero atoms. This conditional-law construction asserts no visibility threshold or quantum measurement realization."))),
                DescribeRole.Theorem))));
}

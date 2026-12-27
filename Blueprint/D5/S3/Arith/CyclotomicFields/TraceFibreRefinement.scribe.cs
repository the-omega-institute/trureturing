using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class TraceFibreRefinementDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/CyclotomicFields/TraceFibreRefinement";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Trace fibre refinement: actual dyadic pair transform and finite valuation counts",
        H("Exact pair-transform fibres and arithmetic valuation rectangles"), Blocks(
            Describe.Lean(DescribeId.Create("sum-diff-equiv"),
                DeclarationHandle.Create(Gid + ".sumDiffEquiv"),
                H("Exact sum and difference equivalence with an inverse of two"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In any commutative ring R, given c with 2c=1, the map (x,y) to (x−y,x+y) is an equivalence. Its inverse maps (A,B) to (c(A+B),c(B−A)); both inverse equations are proved. In particular this supports independence under an invertible pair transform at odd prime-power precision, conditional on the corresponding uniform finite input law."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("dyadic-sum-diff-image"),
                DeclarationHandle.Create(Gid + ".dyadic_sum_diff_image"),
                H("Exact same-parity image criterion modulo twice an integer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary signed integers A, B and M, there are signed x,y with 2M dividing both x−y−A and x+y−B if and only if two divides A+B. The forward implication adds the divisibilities; the reverse implication uses the exact integer half of A+B and constructs both coordinates. This is an integer representative existence statement, including M=0, not yet a cardinality statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dyadic-sum-diff-fibre"),
                DeclarationHandle.Create(Gid + ".dyadic_sum_diff_fibre"),
                H("Exact half-modulus pair fibre relation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For signed x,y,u,v,M, equality of both sum and difference modulo 2M is equivalent to equality of the difference modulo 2M together with equality of the first coordinate modulo M. Adding the two congruences and cancelling the factor two proves necessity, and subtraction proves sufficiency. This gives the precise half-modulus loss before counting actual finite fibres."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dyadic-sum-diff-half-shift"),
                DeclarationHandle.Create(Gid + ".dyadic_sum_diff_half_shift"),
                H("Simultaneous half-modulus translation preserves both pair observations"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary signed x,y,M, translation of both inputs by M leaves their difference and sum congruent to the former values modulo 2M. Together with the exact half-modulus relation, this identifies the second candidate lift; the actual two-point count is proved below."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("prime-product-threshold"),
                DeclarationHandle.Create(Gid + ".prime_product_threshold"),
                H("Prime-product divisibility is an exact sum-of-valuations threshold"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For natural p,n,x,y, assume p prime and x,y nonzero. Then p^n divides xy exactly when n is at most the sum of the p-coordinates of the prime factorizations of x and y. The theorem uses multiplicativity of natural factorization; zero representatives are handled separately in the written tail law."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("divisible-representatives-card"),
                DeclarationHandle.Create(Gid + ".divisible_representatives_card"),
                H("Exact count of divisible representatives on a full finite power interval"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive natural p and natural h,k with k≤h, the number of z in Fin(p^h) whose natural value is divisible by p^k is exactly p^(h−k). Division by the positive power gives a bijection onto the complete target interval; this includes k=0 and k=h and does not require p prime."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("valuation-shell-rect-budget"),
                DeclarationHandle.Create(Gid + ".valuation_shell_rect_budget"),
                H("Exact common budget of all valuation-shell rectangles"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For all natural p,h,n,j with j<n≤h, the product of the cardinal difference p^(h−j)−p^(h−j−1) and p^(h−(n−j)) is exactly (p−1)p^(2h−n−1). This arithmetic identity is valid with natural truncated subtraction and accounts for one rectangle in the written independent two-point depth calculation. It does not itself assert the full finite pair count or its normalized sum."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dyadic-two-kernel"),
                DeclarationHandle.Create(Gid + ".dyadic_two_kernel"),
                H("Exact kernel of multiplication by two at positive binary precision"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For natural h and z in the actual finite ring ZMod(2^(h+1)), 2z=0 holds exactly when z is zero or the half-modulus residue 2^h. The proof cancels two in the natural representative condition and bounds the resulting quotient by two. No division by a nonunit in the residue ring is used."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dyadic-actual-pair-fibre-card"),
                DeclarationHandle.Create(Gid + ".dyadic_actual_pair_fibre_card"),
                H("Every nonempty actual dyadic sum-and-difference fibre has exactly two points"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every natural h and fixed ordered residues u,v in ZMod(2^(h+1)), count all ordered pairs x of that same ring with x.1−x.2=u−v and x.1+x.2=u+v. The count is exactly two: the pair (u,v) and its simultaneous translation by the half-modulus residue 2^h. The two are distinct since that residue is nonzero, and the exact two-kernel theorem excludes all other pairs.")),
                    Paragraph(Text("These statements formalize the arithmetic pair-transform and finite rectangle ingredients of the written fixed-golden trace-fibre refinement and two-point depth law. The odd-prime actual powered-subgroup assembly, actual trace-valuation coincidence at every prime, exact critical and regular fibre transition laws, the full normalized tail expression and its finite-to-finite comparison remain written-level claims; this module does not formalize those global orbit deductions, physical marked-carrier realization or Wall–Sun–Sun prime existence."))),
                DescribeRole.Theorem))));
}

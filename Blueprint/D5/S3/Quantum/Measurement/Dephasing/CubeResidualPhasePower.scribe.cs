using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class CubeResidualPhasePowerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much extra phase power does a violation of the independent edge budget require?",
        H("The least residual power for cube class means"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cube-residual-phase-power"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/CubeResidualPhasePower.residual_budget_iff"),
                H("An attainable residual budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Write a, b, c for the three directional edge means, S for their sum and r for the common mean of each of the other four displacement classes. Assume the triangle inequalities, twice r at most S, and twice each edge mean plus twice r at least S. These are the seven nonnegative Walsh weight conditions. Split the means into an independent edge contribution and a residual satisfying the same seven inequalities. For any real k such a split with residual cost at most k exists exactly when k is at least five quarters of max(0,S − 4r).")),
                    Paragraph(Text("If the residual edge means sum to B and its common nonedge mean is t, the cost is (B + 4t)/4. The independent edge bound gives B − 4t ≥ S − 4r. Summing the three single mask constraints gives B ≤ 6t, and 2t ≤ B ensures nonnegative cost. For positive excess d = S − 4r these force t ≥ d/2. Set all three residual edge means to d and t to d/2. The independent part needs only differential powers a + r − S/2, b + r − S/2 and c + r − S/2. For nonpositive excess the independent edge criterion supplies the whole profile.")),
                    Paragraph(Text("The cost represents the total Walsh weight of the residual. Fitting the seven class means leaves individual pairs free. Preserving all twenty-eight pair rates or allowing a common drive across edges changes the question."))),
                DescribeRole.Theorem)
        ), []));
}

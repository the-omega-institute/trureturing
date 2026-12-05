using StrataLint.TestSupport;
using Xunit;
using FactAttribute = Xunit.SkippableFactAttribute;

namespace StrataLint.Cache.Tests;

public sealed class LeanCachePublishTests
{
    [Fact]
    public void PrPreparationActivatesOnlyForSourceHeadOrActualMerge() => Run("pr");

    [Fact]
    public void ActionsSeedsValidateRestoreAndSnapshotMaterial() => Run("snapshot");

    [Fact]
    public void ActionsInputPartitionUsesPinnedGenerationAndElanKey() => Run("partition");

    private static void Run(string suite)
    {
        if (OperatingSystem.IsWindows()) return;
        var root = TestRepositoryLayout.FindRoot();
        var project = Path.Combine(root, "Meta/cache-publish-contracts");
        var result = EngineeringProcess.Process(root, "mise",
            ["-C", project, "exec", "http:trureturing-cache-publish-contracts", "--",
             "trureturing-cache-publish-contracts", suite, "--repository", root],
            hangGuard: TestBudgets.LongWorkflowProcessHangGuard, maximumOutputBytes: 1024 * 1024);
        Assert.True(result.Exit == 0, result.Text);
    }
}
